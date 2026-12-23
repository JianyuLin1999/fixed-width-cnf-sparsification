import WalkMax

/-!
# Bounds for the bottom binomial atoms on the polynomial scale
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Single
variable {j : ℕ}

theorem upper_mass (hm : 0 < m) (hr : 0 < r) (j : ℕ) :
    r * rare m j ≤ exp (1 + j * log m - gap m r) := by
  have hp : (0:ℝ) < m := by positivity
  have h (i : ℕ) : small j i ≤ exp (j * log m + i * (-log m)) := by
    unfold small
    split
    next hl =>
      apply one_le_exp_iff.mpr
      rw [mul_neg,←sub_eq_add_neg]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hl (log_natCast_nonneg _))
    exact (exp_pos _).le
  have ht := trial_mono h m
  rw [trial_transform,exp_neg,exp_log hp,div_pow] at ht
  have hl : (1+(m:ℝ)⁻¹)^m ≤ exp 1 := by
    have he : 1+(m:ℝ)⁻¹ ≤ exp ((m:ℝ)⁻¹) := by linarith [add_one_le_exp ((m:ℝ)⁻¹)]
    exact (pow_le_pow_left₀ (by positivity) he m).trans_eq
      (by rw [←exp_nat_mul,mul_inv_cancel₀ hp.ne'])
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  rw [sub_eq_add_neg,exp_add,vacancies m hr,exp_add,zero]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hl (by positivity)) (exp_pos _).le)
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem lower_mass (hm : 0 < m) (hr : 0 < r) (hj : 2*j ≤ m) :
    exp (j * log m - gap m r) ≤ Gates.divisor j * (r * rare m j) := by
  rw [sub_eq_add_neg,exp_add,vacancies m hr,exp_nat_mul,exp_log (by positivity : (0:ℝ) < m)]
  have hz := zero_pos m
  calc
    _ ≤ Gates.divisor j * m.choose j * (r * zero m) := by
      exact mul_le_mul_of_nonneg_right (Gates.choose_lower hj) (by positivity)
    _ = Gates.divisor j * (r*(m.choose j*zero m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Gates.exact_j m j) (Nat.cast_nonneg _)) (Gates.divisor_pos j).le

theorem aggregate (hm : 0 < m) (hr : 0 < r) (j : ℕ) :
    (j+1:ℝ)*(1-r*rare m j) ≤ capacity m r := by
  refine le_trans ?_ (lower hm hr j)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [sub_eq_add_neg] using one_add_mul_le_pow
    (show -2 ≤ -rare m j by linarith [(rare_bounds m j).2]) r

end Single

end
end Flagship.Containers.Routing.Half.Walk
