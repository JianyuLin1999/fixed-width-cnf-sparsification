import FiberBalance
import FiberMarginal

/-!
# Availability on an arbitrary subset at the logarithmic scale
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

omit [DecidableEq V] in
def spare (W : Finset V) (p q T : ℝ) := W.card - (1-p)*(T/q)

theorem baseline (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hu : p < 1) (hs : A ⊆ W) :
    A.card - 3*deficit W p H A ≤ spare W p q T := by
  have hp := (mul_pos (Erasure.scale_pos r) hq).trans_le hh
  have he := Erasure.price (restrict_rank hr A) hq hh hu
    (restrict_heavy hr.base ht hq.le A)
  have hb := chance_pos hp hu A (H:=H) (Y:=∅)
    (fun E he h => (hr E he).1.ne_empty (subset_empty.mp h))
  have hc := restrict_chance hp hu H A A ∅
  have hx : chance A p (induced H A) ∅ = coin A p (okay (induced H A)) := by
    simp [chance,scalar]
  rw [←hx] at he
  have hf := mul_le_mul_of_nonneg_left ((neg_le_neg (log_le_log hb hc)).trans
    (section_cost hs hp hu hr.base)) (show 0 ≤ 3*q by positivity)
  have hg := mul_le_mul_of_nonneg_left (he.trans hf) (show 0 ≤ 1-p by linarith)
  have hd := mul_le_mul_of_nonneg_right (clock_bound hu)
    (show 0 ≤ 3*q*deficit W p H A from mul_nonneg (by positivity)
      (deficit_nn hp hu hr.base A))
  have hw : ((W \ A).card : ℝ)+A.card = W.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have hv := mul_nonneg (sq_nonneg p)
    (mul_nonneg hq.le (Nat.cast_nonneg (α:=ℝ) (W \ A).card))
  unfold spare
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  rw [sub_mul _ ((1-p)*(T/q)),show (1-p)*(T/q)*(p*q) = (1-p)*p*T by field_simp]
  linarith only [hg,hd,hv,congrArg (fun z => p*q*z) hw]

end
end Flagship.Containers.Routing.Fibers
