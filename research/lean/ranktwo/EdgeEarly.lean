import EdgeSquare
import EdgeRates

/-!
# Removal with a state-dependent probability before time two
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem early_shift (ht : 0 < t) (ht' : t ≤ 2) (hd : 1 < d) (hv : d-1 ≤ t/2) :
    (1-t/12)*(rate (rebate t) d - rate (rebate t) 1 + (d-1)/2) ≤
    (1-t/12)*t*(1+t/4)/(6*(1+t))*(d-1) := by
  have hb := rebate_pos ht
  have hs : rebate t + rebate t*d ≤ (t/(1+t))*(2+t/2) := by
    linarith only [mul_le_mul_of_nonneg_left hv hb.le,
      mul_le_mul_of_nonneg_right (rebate_hi ht.le) (show (0:ℝ) ≤ 2+t/2 by positivity)]
  have h := (rate_shift hb hd.le).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hd.le))
      (by norm_num : (0:ℝ) ≤ 12))
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 1-t/12 by linarith)).trans_eq ?_
  field_simp
  ring

theorem early_gap (ht : 0 < t) (hu : u ≤ 1) (hd : 1 < d) :
    2 * (saving u d ((1-u)/(d-u)) - demand t ((1-t/12)/2) u d) =
    ((1-u)-(d-1))^2/(2*((1-u)+(d-1))) + t/24*((1-u)-(d-1)) -
      (1+t/12)*(rate t u - rate t 1 - (1-u)/2) -
      (1-t/12)*(rate (rebate t) d - rate (rebate t) 1 + (d-1)/2) := by
  rw [saving,demand,offset ht,show 1-u+(d-1)=d-u by ring]
  have := sub_pos.mpr (hu.trans_lt hd)
  field_simp
  ring

theorem early (ht : 0 < t) (ht' : t ≤ 2) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hd : 1 < d) (hv : rebate t * d ≤ log (t/rebate t)) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, demand t ((1-t/12)/2) u d + t^2/100000 * strain u d ≤ saving u d p := by
  have h := sub_pos.mpr (hu'.trans_lt hd)
  have ha := sub_nonneg.mpr hu'
  refine ⟨(1-u)/(d-u),⟨div_nonneg ha h.le,(div_le_one h).mpr (by linarith)⟩,?_⟩
  have hm : d-1 ≤ t/2 := by linarith [ceiling ht hv]
  have he := early_gap ht hu' hd
  have hl := local_square ht ht' ha (by linarith) (sub_pos.mpr hd) hm
  rw [strain,abs_of_nonpos (sub_nonpos.mpr hd.le)]
  linarith only [he,hl,rate_discount ht ht' hu hu',early_shift ht ht' hd hm,
    mul_nonneg (sq_nonneg t) ha,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hd.le)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
