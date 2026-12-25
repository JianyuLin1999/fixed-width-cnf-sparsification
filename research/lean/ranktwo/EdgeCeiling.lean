import EdgeTime

/-!
# The weighted degree ceiling at a point below the proposed bound
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def clearance (x : ℝ) : ℝ := rebate x*(1+x/2) + log (rebate x) - log x

def margin (x : ℝ) : ℝ :=
  (1+x/2+1/rebate x)/(2*exp x-1) + rebate x/2 - 1/x

theorem margin_d (hx : 0 < x) : HasDerivAt clearance (margin x) x := by
  have h := rebate_d hx.le
  have hp := rebate_pos hx
  have := safe_den hx.le
  convert ((h.mul (((hasDerivAt_id' x).div_const 2).const_add 1)).add
    (h.log hp.ne')).sub (hasDerivAt_log hx.ne') using 1 <;> try rfl
  simp only [margin]
  field_simp
  ring

theorem margin_nn (hx : 0 < x) : 0 ≤ margin x := by
  have hp := rebate_pos hx
  have hq := safe_den hx.le
  have hl : (1+x)/x ≤ 1/rebate x := by
    rw [div_le_div_iff₀ hx hp,one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (rebate_hi hx.le)
  have hm := div_le_div_of_nonneg_right (add_le_add_right hl (1+x/2)) hq.le
  have hn := div_le_div_of_nonneg_right (rebate_lo hx.le) (show (0:ℝ) ≤ 2 by norm_num)
  unfold margin
  apply sub_nonneg.mpr
  refine le_trans ?_ (add_le_add hm hn)
  field_simp
  linarith only [poly_high hx.le]

theorem clearance_nn (ht : 0 < t) : 0 ≤ clearance t := by
  by_contra! hh
  let s := min t (min 1 (-(clearance t)/2))
  have h : 0 < s := lt_min ht (lt_min one_pos (by linarith))
  have hu : s ≤ t := min_le_left _ _
  have h₁ : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : s ≤ -(clearance t)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hi := rising hu (F:=clearance) (g:=margin)
    (fun x hx => margin_d (h.trans_le hx.1)) fun x hx => margin_nn (h.trans_le hx.1)
  have hb := rebate_pos h
  have hl : s / rebate s ≤ 1+s+s^2/6 := by
    rw [div_le_iff₀ hb,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (rebate_lo h.le)
  have hk := (log_le_sub_one_of_pos (div_pos h hb)).trans (sub_le_sub hl le_rfl)
  rw [log_div h.ne' hb.ne'] at hk
  have he : 0 ≤ rebate s * (1+s/2) := by positivity
  unfold clearance at *
  nlinarith only [hi,hk,he,h₂,h,h₁,mul_le_mul_of_nonneg_left h₁ h.le]

theorem ceiling (ht : 0 < t) (hd : rebate t * d ≤ log (t / rebate t)) : d ≤ 1+t/2 := by
  have hb := rebate_pos ht
  rw [log_div ht.ne' hb.ne'] at hd
  apply le_of_mul_le_mul_left _ hb
  have := clearance_nn ht
  unfold clearance at this
  linarith

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
