import LastFault

/-!
# Pay for the entire interval with a specified uncovered set only once
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}

theorem incident_cost (hr : Run (pairs n) R) (hS : S.card = s) (hs : 0 < s)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : Pin.Boost (n-s+1) (n-s) Δ (Pin.sizeAt (n-s) Δ) q) :
    (coin (pairs n) q fun A => mark (incident Δ s S R A)) ≤
      fee Δ s n S (subrun (keep s S) R) := by
  have h₁ : (coin (pairs n) q fun A => mark (incident Δ s S R A)) ≤ 1 := by
    rw [←coin_fixed (pairs n) q 1]
    exact coin_mono hq hu (fun A _ => mark_upper _)
  by_cases h : ∃ G ∈ R, unhit Δ G = S
  swap
  · refine le_trans ?_ (fee_range _ _ _ _ _).1
    rw [←coin_fixed (pairs n) q 0]
    exact coin_mono hq hu fun A _ => (mark_false (fun ⟨G,hg,he,_⟩ => h ⟨G,hg,he⟩)).le
  obtain ⟨G,hg,he,hi⟩ := first_time hr h s
  have hc : isolatedCount Δ (inside (keep s S) G) ≤ 0 :=
    covered_inside (by rw [he];exact keep_eq hS)
  refine le_min h₁ ?_
  by_cases ha : almostEvery (inside (keep s S) G) (Δ+1) (Pin.sizeAt (n-s) Δ)
  · refine le_trans ?_ (le_add_of_nonneg_left (mark_nonneg _))
    exact (coin_mono hq hu (fun A _ => mark_order (hi A))).trans
      (lift_cost (keep_eq hS) (card_pos.mp (by omega)) ha hq hu hb)
  have ht : shortage Δ (Pin.sizeAt (n-s) Δ) (subrun (keep s S) R) :=
    ⟨_,mem_image_of_mem _ hg,hc,ha⟩
  rw [mark_true ht]
  refine h₁.trans (le_add_of_nonneg_right ?_)
  unfold Pin.cost Pin.loss
  exact add_nonneg (slack_pos _).le (add_nonneg (by positivity) (slack_pos _).le)

def delayed (Δ s : ℕ) (B : Host n) (R : Finset (Host n)) (A : Host n) :=
  ∃ G ∈ R, B ⊆ G ∧ isolatedCount Δ G = s ∧ ¬UniversalOn (G ∪ A) (n-s+1) Δ

theorem enumeration (Δ s : ℕ) (B : Host n) (R : Finset (Host n)) (A : Host n) :
    mark (delayed Δ s B R A) ≤ ∑ S ∈ layer n s,
      mark (S ⊆ unhit Δ B) * mark (incident Δ s S R A) := by
  have ht (S : Finset (Fin n)) (_ : S ∈ layer n s) :
      0 ≤ mark (S ⊆ unhit Δ B) * mark (incident Δ s S R A) :=
    mul_nonneg (mark_nonneg _) (mark_nonneg _)
  by_cases h : delayed Δ s B R A
  · rw [mark_true h]
    obtain ⟨G,hg,hb,hc,hu⟩ := h
    have hl : unhit Δ G ∈ layer n s := mem_powersetCard.mpr ⟨subset_univ _,hc⟩
    refine le_trans ?_ (single_le_sum ht hl)
    rw [mark_true (hit_more hb Δ),mark_true (show incident Δ s (unhit Δ G) R A from
      ⟨G,hg,rfl,hu⟩),mul_one]
  rw [mark_false h]
  exact sum_nonneg ht

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
