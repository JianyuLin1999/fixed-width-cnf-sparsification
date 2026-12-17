import LiteralSplit

/-!
# An exponential potential for the two asymmetric branches
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


variable {j i j' i' : ℕ} {z : ℝ}

def potential (z : ℝ) (w j i : ℕ) := Real.exp (j/z + i*Real.log (1+z)/w)

theorem potential_one (hz : 1 ≤ z) (hw : 0 < w) (i j : ℕ) : 1 ≤ potential z w j i := by
  have he := zero_lt_one.trans_le hz
  have hl := Real.log_nonneg (by linarith only [hz] : 1 ≤ 1+z)
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem potential_mono (hz : 1 ≤ z) {j' i' : ℕ} (hj : j ≤ j') (hi : i ≤ i') :
    potential z w j i ≤ potential z w j' i' := by
  have he := zero_lt_one.trans_le hz
  have hl := Real.log_nonneg (by linarith only [hz] : 1 ≤ 1+z)
  unfold potential
  gcongr

theorem two_weights (hz : 1 ≤ z) :
    Real.exp (-(1/z)) + Real.exp (-Real.log (1+z)) ≤ 1 := by
  have he := zero_lt_one.trans_le hz
  have hp : 0 < 1/z+1 := by positivity
  rw [Real.exp_neg,Real.exp_neg,Real.exp_log (by positivity)]
  refine (add_le_add_left ((inv_le_inv₀ (Real.exp_pos _) hp).mpr (Real.add_one_le_exp _)) _).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem branches (hz : 1 ≤ z) (hw : 0 < w)
    (hj : j' < j) (hj' : u ≤ j) (hi : i' + w ≤ i) :
    potential z w j' i + potential z w u i' ≤ potential z w j i := by
  have he := zero_lt_one.trans_le hz
  have hl := Real.log_nonneg (by linarith only [hz] : 1 ≤ 1+z)
  have h₁ : potential z w j' i ≤ potential z w j i * Real.exp (-(1/z)) := by
    rw [potential,potential,← Real.exp_add,Real.exp_le_exp]
    have ht : (j':ℝ)+1 ≤ j := by exact_mod_cast hj
    linarith only [div_le_div_of_nonneg_right ht he.le,add_div (j':ℝ) 1 z]
  have h₂ : potential z w u i' ≤ potential z w j i * Real.exp (-Real.log (1+z)) := by
    apply (potential_mono (w:=w) hz hj' (le_refl i')).trans
    rw [potential,potential,← Real.exp_add,Real.exp_le_exp]
    have ht : (i':ℝ)+w ≤ i := by exact_mod_cast hi
    have hx : 0 < (w:ℝ) := by positivity
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hl) hx.le
    rw [add_mul,add_div,mul_div_cancel_left₀ _ hx.ne'] at hh
    linarith only [hh]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (two_weights hz)

end
end Robust.Wide
