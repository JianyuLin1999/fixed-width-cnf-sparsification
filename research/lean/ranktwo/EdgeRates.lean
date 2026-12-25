import EdgeBounds
import EdgeCeiling

/-!
# Two rates and the charge recovered by removing a selected vertex
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem offset (ht : 0 < t) :
    rate (rebate t) 1 = 1 + rate t 1 := by
  rw [rates (rebate_pos ht) one_pos,rates ht one_pos,mul_one,mul_one,rebate_exp ht.le,exp_neg]
  have h := den ht
  have h' : 2 - (exp t)⁻¹ - 1 ≠ 0 := by
    rw [←exp_neg,←rebate_exp ht.le]
    exact (den (rebate_pos ht)).ne'
  rw [div_eq_iff h']
  field_simp
  ring

theorem lipschitz (ht : 0 < t) (hu : 0 ≤ u) (hv : u ≤ 1) :
    rate t u - rate t 1 ≤ (1-u)/2 := by
  have h := mul_le_of_le_one_right ht.le hv
  rcases h.eq_or_lt with he|he
  · have h' : u = 1 := by exact mul_left_cancel₀ ht.ne' (by simpa only [mul_one] using he)
    simp [h']
  obtain ⟨z,hz,hh⟩ := kmean (mul_nonneg ht.le hu) he
  have hl := slope_lo ((mul_nonneg ht.le hu).trans_lt hz.1)
  unfold rate
  rw [mul_one]
  field_simp
  linarith only [hh,mul_nonneg hl (sub_nonneg.mpr he.le)]

theorem rate_shift (ht : 0 < t) (hd : 1 ≤ d) :
    rate t d - rate t 1 + (d-1)/2 ≤ (t+t*d)*(d-1)/12 := by
  have h := change_hi ht.le (le_mul_of_one_le_right ht.le hd)
  rw [evenPart,evenPart] at h
  unfold rate
  rw [mul_one]
  field_simp
  linarith only [h]

theorem rate_discount (ht : 0 < t) (ht' : t ≤ 2) (hu : 0 ≤ u) (hv : u ≤ 1) :
    (1+t/12)*(rate t u - rate t 1 - (1-u)/2) ≤
      -(t/6)*((1-u)-(1-u)^2/2) := by
  have h := change_lo (mul_nonneg ht.le hu) (mul_le_of_le_one_right ht.le hv) ht'
  rw [evenPart,evenPart,div_le_iff₀ (by positivity)] at h
  unfold rate
  rw [mul_one]
  field_simp
  linarith only [h]

def saving (u d p : ℝ) := 2*p*(1-u)-p^2*(d-u)

def demand (t θ u d : ℝ) :=
  (1-θ)*(rate t u - rate t 1) + θ*(rate (rebate t) d - u - rate t 1)

def strain (u d : ℝ) := |1-d| + (d-u)

theorem demand_low (ht : 0 < t) (hθ : θ ∈ Set.Icc (0:ℝ) (1/2)) (hu : 0 ≤ u)
    (hd : u ≤ d) (hd' : d ≤ 1) :
    demand t θ u d + 1/4 * strain u d ≤ saving u d 1 := by
  have ha : 0 ≤ 1-θ := by linarith [hθ.2]
  have h₁ := mul_le_mul_of_nonneg_left (lipschitz ht hu (hd.trans hd')) ha
  have h₂ := mul_le_mul_of_nonneg_left (lipschitz (rebate_pos ht) (hu.trans hd) hd') hθ.1
  rw [offset ht] at h₂
  rw [strain,abs_of_nonneg (sub_nonneg.mpr hd')]
  unfold demand saving
  linarith only [h₁,h₂,sub_nonneg.mpr hd',
    mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr (hd.trans hd')),
    mul_nonneg ha (sub_nonneg.mpr hd')]

theorem demand_anti (ht : 0 < t) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ u) (hd : y ≤ d) : demand t θ u d ≤ demand t θ x y := by
  have h₁ := rate_dec ht hx hu
  have h₂ := rate_dec (rebate_pos ht) hy hd
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub h₁ le_rfl) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h₂ hu) le_rfl) hθ.1)

def boost (t : ℝ) := 1/(1000*t)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
