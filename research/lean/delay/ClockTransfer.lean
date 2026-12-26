import ClockRecords

/-!
# An arbitrary charge controlled after deleting its pivot
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

open Erasure (Frontier Record records record_iff source target draw draw_pos pinned_nn
  test_decreasing test_ignore)
def expose (d : V → ℝ) : V → ℝ := fun i => draw (d i)

theorem expose_pos (hd : 0 ≺ d) : 0 ≺ expose d :=
  fun i => draw_pos (hd i)

structure Charges [DecidableEq V] (P d : V → ℝ) (η : ℝ) (l : Finset V → ℝ) : Prop where
  pos : 0 ≺ d
  rate : 0 < η
  small : η ≤ 1
  nn : ∀ F, 0 ≤ l F
  multi : ∀ F, 1 < F.card → ∀ i ∈ F, l F ≤ η*P i * ∏ j ∈ F.erase i, d j

theorem scaled_draw (d : V → ℝ) (S : Finset V) (t : ℝ) :
    (∏ i ∈ S, expose d i / t) = (draw 1/t)^S.card * ∏ i ∈ S, d i := by
  rw [←prod_const (s:=S),←prod_mul_distrib]
  exact prod_congr rfl fun i _ => by unfold expose draw; ring

variable [DecidableEq V]

theorem reduced_product (hi : i ∈ F) (hf : F ⊆ E) (d : V → ℝ) :
    (∏ v ∈ E.erase i, d v) =
      (∏ v ∈ E \ F, d v) * ∏ v ∈ F.erase i, d v := by
  have he : E.erase i \ F.erase i = E \ F := by
    ext v
    by_cases h : v = i
    · simp [h,hi]
    simp [h]
  have hu : F.erase i ⊆ E.erase i := erase_subset_erase _ hf
  rw [←he]
  exact (prod_sdiff hu).symm

theorem key_price (hd : 0 ≺ d) (hi : i ∈ F) (hf : F ⊆ E) (hk : k < F.card)
    (he : (E.erase i).card ≤ 2*k) (hx : 0 ≤ x)
    (hc : (∏ v ∈ E.erase i, expose d v/2^(23:ℕ))*x ≤ (∏ v ∈ E \ F, expose d v)*y) :
    (∏ v ∈ F.erase i, d v)*x ≤ (1/(2:ℝ)^(5*(2*k)))*y := by
  have hm : (E.erase i).card = (E \ F).card + (F.card-1) := by
    rw [card_erase_of_mem (hf hi),card_sdiff_of_subset hf]
    have := card_le_card hf
    omega
  have hr : 0 < ∏ v ∈ E \ F, d v := prod_pos fun v _ => hd v
  have h₁ : 0 ≤ ∏ v ∈ F.erase i, d v := prod_nonneg fun v _ => hd.le v
  have h₂ := scaled_draw d (E \ F) 1
  simp only [div_one] at h₂
  rw [scaled_draw,reduced_product hi hf,h₂] at hc
  have hu : (draw 1/2^(23:ℕ))^(E.erase i).card * ((∏ v ∈ F.erase i, d v)*x) ≤
      draw 1 ^ (E \ F).card * y := by
    apply le_of_mul_le_mul_left _ hr
    simpa only [mul_left_comm,mul_comm,mul_assoc] using hc
  simpa only [one_pow,one_mul] using
    Erasure.long_compare one_pos hk hm he (mul_nonneg h₁ hx) hu

theorem record_transfer (ht : Chosen W P p K f) (hg : Frontier W K G (2*k))
    (hl : Charges P d η l) (ha : expose d ≺ p) (hk : 0 < k)
    {u : Record V} (hd : u ∈ records W G (2*k)) :
    l u.2.1 * ex W (expose d) (red W p (expose d) f) (source G u) ≤
      η/2^(5*(2*k)) * (P u.1 *
        ex W (shrunk (expose d)) (red W p (shrunk (expose d)) f) (target G u)) := by
  rcases u with ⟨i,F,E⟩
  obtain ⟨_,_,he,hi,hf,hk'⟩ := record_iff.mp hd
  have hs := hg.face E he i (hf hi)
  have hm : (E.erase i).card ≤ 2*k :=
    (card_le_card (erase_subset _ _)).trans (hg.rank _ he).2.2
  have hn : k < F.card := by omega
  have hp := expose_pos hl.pos
  have hdr := ht.prob.red hp ha
  have hh := ht.pin_transport hp ha (R:=E \ F)
    (sdiff_subset.trans (hg.rank _ he).2.1) hs (test_decreasing G F E W)
    (test_ignore (erase_subset i E) G F)
  have hx : 0 ≤ ex W (expose d) (red W p (expose d) f) (source G (i,F,E)) :=
    hdr.lower (fun _ _ _ => pinned_nn _ _ _ _ _)
  have hw := key_price hl.pos hi hf hn hm hx hh
  refine le_trans (mul_le_mul_of_nonneg_right (hl.multi F (by omega) i hi) hx) ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hw
    (mul_nonneg hl.rate.le (ht.times.pos.le i))).trans_eq ?_
  simp only [target]
  ring

end
end Flagship.Containers.Routing.Vertex
