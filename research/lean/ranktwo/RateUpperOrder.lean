import RateUpperPair

/-!
# The optimal order of the upper stability coefficient at every positive time
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {t C : ℝ}

theorem rebate_fraction (ht : 0 < t) : t/(1+2*t) ≤ rebate t := by
  have hx : 0 < 2 - exp (-t) := zero_lt_one.trans_le (safe_time ht.le)
  have hr := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hr
  have hi : exp (-t) ≤ 1/(1+t) := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [add_one_le_exp t])
  have hv : (2-exp (-t))⁻¹ ≤ (1+t)/(1+2*t) := by
    rw [←one_div,div_le_div_iff₀ hx (by positivity)]
    linarith only [(le_div_iff₀ (by positivity)).mp hi]
  rw [rebate]
  linarith only [hr,hv,show t/(1+2*t) + (1+t)/(1+2*t) = 1 by field_simp; ring]

theorem ValidUpper.order (h : ValidUpper t C) (ht : 0 < t) :
    (t + t^2)/45 ≤ C := by
  rcases le_total t 4 with hs|hs
  · have h₁ : t/9 ≤ C :=
      (div_le_div_of_nonneg_left ht.le (by positivity)
        (show 1+2*t ≤ 9 by linarith only [hs])).trans
          ((rebate_fraction ht).trans (h.singleton ht))
    linarith only [h₁,mul_le_mul_of_nonneg_left hs ht.le]
  have h₁ : (1:ℝ)/3 ≤ 1 - rebate 1 := by
    linarith only [rebate_hi zero_le_one]
  have h₂ : t^2/24 ≤ C := by
    linarith only [h.pair ht,mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
      (rebate_pos ht).le,mul_le_mul_of_nonneg_left hs ht.le]
  linarith only [h₂,mul_le_mul_of_nonneg_left hs ht.le,ht]

/-- Uniform upper and lower comparisons for the best possible upper coefficient. -/
theorem upper_order (ht : 0 < t) :
    ValidUpper t (4*(t+t^2)) ∧ ∀ C, ValidUpper t C → (t+t^2)/45 ≤ C := by
  refine ⟨?_,fun _ h => h.order ht⟩
  intro V inst H G W w hr hw hh hc
  exact (upperRate_valid ht hr hw hh hc).trans (mul_le_mul_of_nonneg_right
    (by unfold upperRate; linarith only [sq_nonneg t]) (rho_nn hw _ _))

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
