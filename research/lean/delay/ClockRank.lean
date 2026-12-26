import ClockReserve

/-!
# Rank halving with nonmultiplicative test charges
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

open Erasure (Frontier inner_frontier inner_cover afterSet next_rank next_safe
  surcharge surcharge_nn surcharge_step)
variable [DecidableEq V]

def CostBound (W : Finset V) (P d : V → ℝ) (η : ℝ)
    (l : Finset V → ℝ) (n k : ℕ) :=
  ∀ ⦃K : Graph V⦄ ⦃p : V → ℝ⦄ ⦃f : Finset V → ℝ⦄ ⦃H : Graph V⦄ ⦃x : ℝ⦄,
    Trial W P p K f → Left P p d η l n → ranked H W k → (∀ X ∈ K, Legal H X) →
      Lower l x H → (5/8-3*η/16)*x ≤ surcharge η k*action W P p K f

theorem short_charge (ht : Chosen W P p K f) (hu : Left P p d η l (n+1))
    (hg : Frontier W K G (2*k)) (hc : Covers G H) (hx : Lower l x H)
    (hl : Charges P d η l) (hk : 0 < k) (ih : CostBound W P d η l n k) :
    (5/8-3*η/16) * (x - ex W (expose d) (red W p (expose d) f)
      (fun X => ∑ F ∈ big G (2*k) X, l F)) ≤ surcharge η k * action W P p K f := by
  obtain ⟨_,hs,hb,hr⟩ := hu.step ht.times hl.pos
  let b := remProb p (expose d)
  have hmarg := hs.margin ht.prob
  let D := fun X => action W P b (afterSet K X) (blue W b f X)
  have he := hmarg.le
    (g:=fun X => (5/8-3*η/16) * (x-∑ F ∈ big G (2*k) X, l F))
    (h:=fun X => surcharge η k*D X)
    (fun X hX hm =>
      ih (hs.after ht.toTrial hb hX hm) hr (next_rank hg.rank X)
        (next_safe hg ht.ideal X) (lower_next hc
          (hg.safe ht.ideal (hs.inside ht.toTrial X hX hm)) hx hl.nn))
  rw [ex_scale,ex_minus,hmarg.const,ex_scale] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hs.carry ht.toTrial) (surcharge_nn hl.rate hk))

theorem double_rank (hk : 0 < k) (hl : Charges P d η l) (ih : CostBound W P d η l n k) :
    CostBound W P d η l (n+1) (2*k) := by
  intro K p f H x ht hu hr hh hx
  obtain ⟨L,g,hL,hg,hc⟩ := select_trial ht
  have hs : ∀ X ∈ L, Legal H X := fun _ hm => hh _ (hL hm)
  have hy := inner_frontier hg.ideal hr
  have he := short_charge hg hu hy (inner_cover hg.ideal hr hs) hx hl hk ih
  obtain ⟨hb,ha,_⟩ := hu.step ht.times hl.pos
  have hf := long_charge hg hy hl hk ha.gap hb
  have hn := (hg.prob.red (expose_pos hl.pos) ha.gap).lower
    (x:=0) (h:=fun X => ∑ F ∈ big (Erasure.inner W L H) (2*k) X, l F)
    (fun _ _ _ => sum_nonneg fun _ _ => hl.nn _)
  have hf' := (mul_le_of_le_one_left hn
    (show 5/8-3*η/16 ≤ 1 by linarith [hl.rate])).trans hf
  have hm := mul_le_mul_of_nonneg_right (surcharge_step hl.rate hk) hg.toTrial.nn
  have hj := mul_le_mul_of_nonneg_left hc (surcharge_nn hl.rate (by omega : 0 < 2*k))
  linarith only [he,hf',hm,hj]

theorem rank_power (W : Finset V) (hc : Charges P d η l) (n : ℕ) :
    CostBound W P d η l n (2^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro K p f H x ht hu hr hh hx
    simp only [surcharge,sub_self,mul_zero,add_zero,one_mul]
    exact lower_pins ht hr hh hc hu hx
  | succ n ih =>
    rw [pow_succ']
    exact double_rank (by positivity) hc ih

theorem action_price (hr : ranked H W r) (hc : Charges P d η l)
    (hu : Left P P d η l (Nat.clog 2 r))
    (hx : 0 ≤ x) (hh : Lower l x H) (ht : Trial W P P K f) (hs : ∀ X ∈ K, Legal H X) :
    (5/8 - 3*η/8)*x ≤ action W P P K f := by
  have hg : ranked H W (2^Nat.clog 2 r) := fun E hm =>
    ⟨(hr E hm).1,(hr E hm).2.1,(hr E hm).2.2.trans (Nat.le_pow_clog (by norm_num) _)⟩
  have hd := rank_power W hc _ ht hu hg hs hh
  have he := Erasure.remove_surcharge hc.rate hc.small one_pos hx ht.nn
    (k:=2^Nat.clog 2 r) (by rw [Erasure.budget,one_mul,mul_comm (action W P P K f)]; exact hd)
  rwa [mul_one] at he

end
end Flagship.Containers.Routing.Vertex
