import EdgeCeiling

/-!
# Uniform logarithmic estimates for the interval from two to five
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem rebate_large (ht : 2 ≤ t) : 61/100 ≤ rebate t := by
  have hp : 0 < t := by linarith
  have hv : 7 ≤ exp t := by
    have he := exp_le_exp.mpr ht
    rw [show (2:ℝ)=1+1 by norm_num,exp_add] at he
    nlinarith [exp_one_gt_d9]
  have he : 0 < 2 - exp (-t) := by linarith [safe_time hp.le]
  have h : 2/(2-exp (-t)) ≤ 14/13 := by
    rw [div_le_iff₀ he,exp_neg]
    field_simp
    linarith
  have hh := log_le_sub_one_of_pos (div_pos (show (0:ℝ) < 2 by norm_num) he)
  rw [log_div (by norm_num) he.ne'] at hh
  unfold rebate
  linarith only [log_two_gt_d9,hh,h]

theorem cost_time (ht : 2 ≤ t) (hd : rebate t * d ≤ log (t/rebate t)) :
    rebate t + rebate t*d ≤ 5/6+t/2 := by
  have hp : 0 < t := by linarith
  have hb := rebate_pos hp
  have hl : 3/5 ≤ rebate t := by linarith [rebate_large ht]
  have hu : rebate t ≤ 1 := (rebate_hi hp.le).trans ((div_le_one (by positivity)).mpr (by linarith))
  have a : log ((3/5)/rebate t) ≤ 3/5 - rebate t := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hb]
    nlinarith
  have b := log_le_sub_one_of_pos (show (0:ℝ) < 5/6 by norm_num)
  have c := log_le_sub_one_of_pos (show 0 < t/2 by positivity)
  have he : t/rebate t = (2 * 2) * (5/6) * (t/2) * ((3/5)/rebate t) := by ring
  rw [he,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by norm_num)] at hd
  linarith only [hd,a,b,c,log_two_lt_d9]

theorem middle_time (ht : 2 ≤ t) (hu : t ≤ 5) (hd : rebate t * d ≤ log (t/rebate t)) :
    (rebate t + rebate t*d)/12 + 1/1000 ≤ t/(12+1/5*t^2) := by
  refine (add_le_add (div_le_div_of_nonneg_right (cost_time ht hd)
    (by norm_num : (0:ℝ) ≤ 12)) le_rfl).trans ?_
  have h := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht)
  have hp : 0 ≤ t+7 := by linarith
  field_simp
  linarith only [ht,hu,h,mul_nonneg h hp]

theorem exp_end (ht : 5 ≤ t) : (201/100)*(1+t/2) ≤ exp (rebate t*(1+t/2)) - 1 := by
  have h : 61/100 ≤ rebate t := rebate_large (by linarith)
  have ha : 21/10 + (3/100+(3/10)*(t-5)) ≤ rebate t*(1+t/2) := by
    nlinarith
  have hb : 8 ≤ exp (21/10) := by
    rw [←log_le_iff_le_exp (by norm_num),show (8:ℝ) = 2*2*2 by norm_num,
      log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have hc := exp_le_exp.mpr ha
  rw [exp_add] at hc
  have hd := mul_le_mul hb (show (3/100+(3/10)*(t-5))+1 ≤
    exp (3/100+(3/10)*(t-5)) from add_one_le_exp _)
    (by linarith) (exp_pos _).le
  linarith

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
