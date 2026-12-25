import EdgeSeries

/-!
# The exact correction and rational bounds at zero
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def rebate (t : ℝ) : ℝ := log (2 - exp (-t))

theorem safe_time (ht : 0 ≤ t) : 1 ≤ 2 - exp (-t) := by
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht)]

theorem safe_den (ht : 0 ≤ t) : 0 < 2*exp t - 1 := by
  linarith [one_le_exp_iff.mpr ht]

theorem rebate0 : rebate 0 = 0 := by norm_num [rebate]

theorem rebate_pos (ht : 0 < t) : 0 < rebate t :=
  log_pos (by linarith [exp_lt_one_iff.mpr (neg_neg_of_pos ht)])

theorem rebate_exp (ht : 0 ≤ t) : exp (rebate t) = 2 - exp (-t) :=
  exp_log (by linarith [safe_time ht])

theorem rebate_d (ht : 0 ≤ t) : HasDerivAt rebate (1/(2*exp t-1)) t := by
  have he : 0 < 2 - exp (-t) := by linarith [safe_time ht]
  convert ((((hasDerivAt_id' t).neg.exp).const_sub 2).log he.ne') using 1 <;> try rfl
  simp only [Pi.neg_apply,exp_neg]
  have := safe_den ht
  field_simp

theorem exp_two (ht : 0 ≤ t) : 1 + t + t^2/2 ≤ exp t := by
  apply sub_nonneg.mp
  apply up (F:=fun s => exp s - (1+s+s^2/2)) (g:=fun s => exp s - (1+s)) ht (by simp)
  · intro s _
    have h := hasDerivAt_id' s
    convert (hasDerivAt_exp s).sub ((h.const_add 1).add ((h.pow 2).div_const 2)) using 1 <;>
      first | rfl | ring
  intro s _
  linarith [add_one_le_exp s]

theorem rebate_hi (ht : 0 ≤ t) : rebate t ≤ t/(1+t) := by
  apply sub_nonneg.mp
  apply up (F:=fun s => s/(1+s) - rebate s)
    (g:=fun s => 1/(1+s)^2 - 1/(2*exp s-1)) ht (by simp [rebate0])
  · intro s hs
    have h := hasDerivAt_id' s
    have he : 0 < 1+s := by positivity
    convert (h.div (h.const_add 1) he.ne').sub (rebate_d hs) using 1 <;> try rfl
    ring
  intro s hs
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (by linarith [exp_two hs]))

theorem rebate_lo (ht : 0 ≤ t) : t/(1+t+t^2/6) ≤ rebate t := by
  apply sub_nonneg.mp
  apply up (F:=fun s => rebate s - s/(1+s+s^2/6))
    (g:=fun s => 1/(2*exp s-1) - (1-s^2/6)/(1+s+s^2/6)^2) ht (by simp [rebate0])
  · intro s hs
    have h := hasDerivAt_id' s
    have he : 0 < 1+s+s^2/6 := by positivity
    convert (rebate_d hs).sub (h.div ((h.const_add 1).add ((h.pow 2).div_const 6)) he.ne')
      using 1 <;> try rfl
    simp only [Pi.pow_apply,Pi.add_apply]
    ring
  intro s hs
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ (by positivity) (safe_den hs),one_mul]
  exact poly_low hs

theorem rebate_le (ht : 0 ≤ t) : rebate t ≤ t :=
  (rebate_hi ht).trans (div_le_self ht (by linarith))

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
