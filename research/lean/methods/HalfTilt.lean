import HalfRows

/-!
# An exponential moment bound with its quadratic constant
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


theorem trial_transform (m : ℕ) (c t : ℝ) :
    trial m (fun i => Real.exp (c + i*t)) = Real.exp c * ((1+Real.exp t)/2)^m := by
  rw [trial,half_sum]
  simp_rw [Real.exp_add,Real.exp_nat_mul]
  rw [←mul_sum,cube_eval,card_univ,Fintype.card_fin,div_pow,mul_div_assoc]

theorem centered (m : ℕ) (d t : ℝ) :
    trial m (fun i => Real.exp (2*t*((m:ℝ)/2-d-i))) =
      Real.exp (-(2*t*d)) * Real.cosh t ^ m := by
  have he : (fun i : ℕ => Real.exp (2*t*((m:ℝ)/2-d-i))) =
      (fun i : ℕ => Real.exp ((-(2*t*d)+m*t) + i*(-2*t))) := by
    funext i;congr 1;ring
  rw [he,trial_transform,Real.exp_add,Real.exp_nat_mul,mul_assoc,←mul_pow]
  have hc : Real.exp t * ((1+Real.exp (-2*t))/2) = Real.cosh t := by
    rw [Real.cosh_eq,←mul_div_assoc,mul_add,mul_one,←Real.exp_add,show t + -2*t = -t by ring]
  rw [hc]

theorem mgf (m : ℕ) (d t : ℝ) :
    trial m (fun i => Real.exp (2*t*((m:ℝ)/2-d-i))) ≤
      Real.exp (-(2*t*d)+m*t^2/2) := by
  rw [centered,Real.exp_add,show (m:ℝ)*t^2/2 = m*(t^2/2) by ring,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _) (by positivity)

theorem tail_slack (m : ℕ) {d t : ℝ} (ht : 0 < t) :
    trial m (fun i => max ((m:ℝ)/2-d-i) 0) ≤
      Real.exp (-(2*t*d)+m*t^2/2) / (2*t) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*t)).mpr
  rw [mul_comm,trial,←law_scale]
  refine le_trans ?_ (mgf m d t)
  apply law_mono (Real.log_nonneg (by norm_num))
  intro S _
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*t),mul_zero]
  exact max_le (by linarith [Real.add_one_le_exp (2*t*(m/2-d-S.card))]) (Real.exp_pos _).le

theorem shortfall (hm : 0 < m) {d : ℝ} (hd : 0 < d) :
    trial m (fun i => max ((m:ℝ)/2-d-i) 0) ≤
      (m/(4*d)) * Real.exp (-(2*d^2/m)) := by
  have ht : 0 < 2*d/m := by positivity
  refine (tail_slack m (d:=d) ht).trans_eq ?_
  rw [show -(2*(2*d/m)*d)+(m:ℝ)*(2*d/m)^2/2 = -(2*d^2/m) by field_simp; ring]
  field_simp
  norm_num

end
end Flagship.Containers.Routing.Half
