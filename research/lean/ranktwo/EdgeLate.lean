import EdgeRates
import EdgeLog

/-!
# Removing a fixed fraction after time two
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def discount (t : ℝ) := rate t 0 - rate t 1

theorem discount_bounds (ht : 0 < t) : discount t ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨sub_nonneg.mpr (rate_dec ht le_rfl zero_le_one),
    (lipschitz ht le_rfl zero_le_one).trans (by norm_num)⟩

theorem discount_hi (ht : 0 < t) :
    discount t ≤ 1/2 - t/(12+1/5*t^2) := by
  have h := below ht.le
  unfold barrier evenPart at h
  simp only [discount,rate,mul_zero,mul_one,kzero]
  rw [←sub_div,div_le_iff₀ ht]
  rw [mul_sub_right_distrib]
  have he : t / (12+1/5*t^2) * t = t^2 / (12+1/5*t^2) := by ring
  rw [he]
  linarith only [h]

theorem mid_shift (ht : 2 ≤ t) (ht' : t ≤ 5) (hd : 1 < d)
    (hv : rebate t*d ≤ log (t/rebate t)) :
    rate (rebate t) d - rate (rebate t) 1 ≤ -(discount t+boost t)*(d-1) := by
  have hp : 0 < t := by linarith
  have ha := rate_shift (rebate_pos hp) hd.le
  have hh := mul_le_mul_of_nonneg_right (middle_time ht ht' hv) (sub_nonneg.mpr hd.le)
  have he := mul_le_mul_of_nonneg_right (discount_hi hp) (sub_nonneg.mpr hd.le)
  have hm : boost t ≤ 1/1000 := by unfold boost; field_simp; linarith
  linarith only [ha,hh,he,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hd.le)]

theorem end_shift (ht : 5 ≤ t) (hd : 1 < d)
    (hv : rebate t*d ≤ log (t/rebate t)) :
    rate (rebate t) d - rate (rebate t) 1 ≤ -(discount t+boost t)*(d-1) := by
  have hp : 0 < t := by linarith
  have hb := rebate_pos hp
  have ha : 0 < 1+t/2 := by positivity
  have hh : rate (rebate t) (1+t/2) ≤ 499/1000 := by
    rw [rates hb ha,div_le_iff₀ (den (mul_pos hb ha))]
    linarith only [exp_end ht,ht]
  have hc : rate (rebate t) (1+t/2) - rate (rebate t) 1 ≤
      -(discount t+boost t) * (1+t/2-1) := by
    have he : rate t 0 * t = 1 := by simp [rate,kzero,hp.ne']
    rw [offset hp,discount]
    have h := rate_pos hp (show (0:ℝ) ≤ 1 by norm_num)
    have hj : boost t * t = 1/1000 := by unfold boost; field_simp
    linarith only [hh,he,h,mul_pos h hp,hj]
  apply le_of_mul_le_mul_right _ (show 0 < 1+t/2-1 by linarith)
  exact (rate_line hb zero_le_one hd.le (ceiling hp hv)).trans
    ((mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hd.le)).trans_eq (by ring))

theorem discount_lo (ht : 2 ≤ t) : 1/(2*t) ≤ discount t := by
  have hp : 0 < t := by linarith
  have h : 1/(exp t-1) ≤ 1/(2*t) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [exp_two hp.le])
  rw [discount,rates hp one_pos,mul_one,rate,mul_zero,kzero]
  linarith only [h,show 1/t=2*(1/(2*t)) by ring]

theorem late_algebra (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hk : 0 < k) (hk' : k ≤ 1/4) (hj : 4*k ≤ m*z)
    (hu' : u ≤ 1) (hd : 1 < d)
    (h₁ : rate t u - rate t 1 ≤ m*(1-u))
    (h₂ : rate (rebate t) d - (1 + rate t 1) ≤ -(m+z)*(d-1)) :
    demand t m u d + k/2*strain u d ≤ saving u d (m+k) := by
  have h₃ : k/2 ≤ 2*k*(1-m)-k^2 := by nlinarith
  have h₄ : k ≤ m*z-2*m*k-k^2 := by nlinarith
  rw [strain,abs_of_nonpos (sub_nonpos.mpr hd.le)]
  unfold demand saving
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-m by linarith),
    mul_le_mul_of_nonneg_left h₂ hm,
    mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr hd.le)]

theorem late (ht : 2 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hd : 1 < d) (hv : rebate t*d ≤ log (t/rebate t)) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, demand t (discount t) u d + 1/(16000*t^2)*strain u d ≤ saving u d p := by
  have hp : 0 < t := by linarith
  have h₁ : rate t u - rate t 1 ≤ discount t*(1-u) := by
    unfold discount
    linarith only [rate_line hp le_rfl hu hu']
  have h₂ : rate (rebate t) d - rate (rebate t) 1 ≤ -(discount t+boost t)*(d-1) := by
    rcases le_total t 5 with h|h
    · exact mid_shift ht h hd hv
    exact end_shift h hd hv
  rw [offset hp] at h₂
  obtain ⟨ha,hb⟩ := discount_bounds hp
  let k := 1/(8000*t^2)
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1/4 := by unfold k; field_simp; nlinarith
  have hj : 4*k ≤ discount t * boost t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (discount_lo ht) (show 0 ≤ boost t by
      unfold boost; positivity))
    unfold boost k
    field_simp
    norm_num
  refine ⟨discount t+k,⟨by linarith,by linarith⟩,?_⟩
  rw [show 1/(16000*t^2)=k/2 by unfold k; ring]
  exact late_algebra ha hb hk hk' hj hu' hd h₁ h₂

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
