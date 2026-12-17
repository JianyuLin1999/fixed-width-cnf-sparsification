import LeafBracket

/-!
# The proposed avoidance exponent holds on the same examples
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}


theorem chance_exp (hs : 0 < s) (n : ℕ) (hm : 0 < m)
    (hp : 0 ≤ p) (hu : p ≤ 1) :
    safeChance s n m p ≤ Real.exp ((2*Real.log 2-p*m) * (n*(s+1:ℝ))) := by
  refine (chance_upper hs n hm hp hu).trans ?_
  have h₁ : (1-p)^(n*(s+1)*m) ≤ Real.exp (-p)^(n*(s+1)*m) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith [Real.add_one_le_exp (-p)]) _
  calc
    _ ≤ (Real.exp (Real.log 2))^(2*s*n) * Real.exp (-p)^(n*(s+1)*m) := by
      rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,←Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith [show 0 ≤ (n:ℝ)*Real.log 2 by positivity]

theorem chance_half (hs : 0 < s) (n : ℕ) (hm : 0 < m)
    (hp : 3*(1/(m:ℝ)) ≤ p) (hu : p ≤ 1) :
    safeChance s n m p ≤ Real.exp (-(p/(2*(1/(m:ℝ)))) * (↑(n*(s+1) : ℕ))) := by
  have h₀ : 0 ≤ p := le_trans (by positivity) hp
  refine (chance_exp hs n hm h₀ hu).trans ?_
  apply Real.exp_le_exp.mpr
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : (3:ℝ) ≤ p*m := (div_le_iff₀ (by positivity : (0:ℝ) < m)).mp (by simpa [div_eq_mul_inv] using hp)
  rw [show p/(2*(1/(m:ℝ))) = p*m/2 by field_simp]
  linarith [Real.log_two_lt_d9]

theorem chance_quarter (hs : 0 < s) (n : ℕ) (hm : 0 < m)
    (hp : 2*(1/(m:ℝ)) ≤ p) (hu : p ≤ 1) :
    safeChance s n m p ≤ Real.exp (-(p/(4*(1/(m:ℝ)))) * (↑(n*(s+1) : ℕ))) := by
  have h₀ : 0 ≤ p := le_trans (by positivity) hp
  refine (chance_exp hs n hm h₀ hu).trans ?_
  apply Real.exp_le_exp.mpr
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : (2:ℝ) ≤ p*m := (div_le_iff₀ (by positivity : (0:ℝ) < m)).mp (by simpa [div_eq_mul_inv] using hp)
  rw [show p/(4*(1/(m:ℝ))) = p*m/4 by field_simp]
  linarith [Real.log_two_lt_d9]

end
end Flagship.Containers.Routing.Leaves
