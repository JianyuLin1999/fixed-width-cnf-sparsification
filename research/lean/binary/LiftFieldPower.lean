import LiftFieldPrice
import LiftCalibration

/-!
# An explicit exponent for the folded witness charge
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

def dimension (α : ℝ) := ⌈88/α⌉₊

theorem dimension_bounds (ha : 0 < α) (hu : α < 1) :
    10 ≤ dimension α ∧ 22 ≤ α/4*(dimension α+1:ℝ) ∧
      α/256 ≤ (↑(19*(dimension α+1):ℕ):ℝ)⁻¹*7 := by
  have hl : 88/α ≤ dimension α := Nat.le_ceil _
  have hh : (dimension α:ℝ) < 88/α+1 := Nat.ceil_lt_add_one (by positivity)
  have hh' : ((dimension α:ℝ)-1)*α < 88 := (lt_div_iff₀ ha).mp (by linarith)
  have h₁ := (div_le_iff₀ ha).mp hl
  refine ⟨?_,by linarith,?_⟩
  · have hx : 10 ≤ (dimension α:ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (dimension α)]
    exact_mod_cast hx
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  push_cast
  linarith

theorem folded_price (ha : 0 < α) (hu : α < 1) (hl : 0 < l)
    (he : 0 < ε) (he' : ε < 1) (hf : ε⁻¹ ≤ (l:ℝ)^(19*(dimension α+1))) :
    fieldBit l ≤ Real.exp (ε^(α/256)) := by
  let r := 19*(dimension α+1)
  have hr := Lift.fractional_price he (by unfold r; omega : 0 < r) hl hf
  refine Real.exp_le_exp.mpr ?_
  have ht := pow_le_pow_left₀ (by positivity) hr 7
  rw [div_pow,one_pow,← Real.rpow_mul_natCast he.le] at ht
  refine ht.trans (Real.rpow_le_rpow_of_exponent_ge he he'.le ?_)
  push_cast
  have h := (dimension_bounds ha hu).2.2
  exact h

end
end Flagship.Folded
