import ShadowCount

/-!
# Safe extension estimate in independent product laws
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

def bit (P : Prop) : ℝ := if P then 1 else 0

omit [DecidableEq V] in
theorem op_pair (W : Finset V) (a b : ℝ) (P : Finset V × Finset V → Prop) :
    law W a (fun X => law W b (fun R => bit (P (X,R)))) =
    (∑ u ∈ (scope W).filter P, cost (odds a) (odds b) u) /
      (Real.exp b)^W.card / (Real.exp a)^W.card := by
  rw [scope,sum_filter,sum_product]
  simp only [law,op,cost,bit,mul_ite,mul_one,mul_zero,mul_div_assoc',mul_sum,←sum_div]

/-- Each pattern E has its own downward closed constraint L E. The left hand side
permits filling missing entries of E from an independent sample while preserving L E. -/
theorem shadow (hd : Down L) (hr : ∀ E ∈ A, E.card ≤ k) (ha : 0 < a) (hb : 0 ≤ b)
    (W : Finset V) :
    law W a (fun Y => law W b (fun R => bit ((Among A L (Y,R)).Nonempty))) ≤
    (1 + odds b / odds a)^k * law W a (fun Y => bit (inPlace A L Y)) := by
  have h := shadow_sum hd hr (show 0 < odds a from sub_pos.mpr
    (Real.one_lt_exp_iff.mpr ha)) (odds_nonneg hb) W
  apply le_trans (b := (1 + odds b / odds a)^k *
    law W a (fun Y => law W b (fun _ => bit (inPlace A L Y))))
  · rw [op_pair W a b (fun u => (Among A L u).Nonempty),
      op_pair W a b (fun u => inPlace A L u.1),←mul_div_assoc,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity)) (by positivity)
  · simp

end Shadow

end
end Flagship.Containers.Routing
