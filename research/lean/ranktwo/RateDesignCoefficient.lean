import RateDesignTest

/-!
# A universal obstruction to lower stability coefficients
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

variable {t C : ℝ}

theorem slope_nonpos {D E : ℝ} (h : ∀ m : ℕ, 4 ≤ m → ((m:ℝ)-1)*D ≤ E) :
    D ≤ 0 := by
  by_contra! hp
  obtain ⟨m,hm⟩ := exists_nat_gt (max 4 (E/D + 1))
  have h₁ : (4:ℝ) < m := (le_max_left _ _).trans_lt hm
  have h₂ : E/D < (m:ℝ)-1 := by linarith only [(le_max_right _ _).trans_lt hm]
  exact (not_lt.mpr (h m (by exact_mod_cast h₁.le))) ((div_lt_iff₀ hp).mp h₂)

/-- The factor depending on the ratio of the logarithmic shift to the rebate
is retained here, before the uniform simplification. -/
theorem coefficient_sharp (ht : 0 < t) (hc : 0 ≤ C) (h : ValidLower t C) :
    C*(log (t/rebate t)/rebate t - 1/4) ≤
      ((t - rebate t) - (log (t/rebate t))^2)/2 := by
  have hb := rebate_pos ht
  have ha := hb.trans_le (ratio_lower ht)
  have he : t*(log (t/rebate t)/rebate t) = log (t/rebate t)*exp (log (t/rebate t)) := by
    rw [exp_log (by positivity)]
    ring
  have hz : rebate t*(log (t/rebate t)/rebate t) = log (t/rebate t) := by field_simp
  apply sub_nonpos.mp
  exact slope_nonpos (fun _ hm => h.finite ht hc hm ha (by positivity) he hz)

/-- Every nonnegative lower coefficient obeys this bound at every positive time. -/
theorem coefficient (ht : 0 < t) (hc : 0 ≤ C) (h : ValidLower t C) :
    C ≤ ((t - rebate t) - (log (t/rebate t))^2) * (2/3) := by
  have hz := (one_le_div (rebate_pos ht)).mpr (ratio_lower ht)
  linarith only [coefficient_sharp ht hc h,mul_le_mul_of_nonneg_left hz hc]

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
