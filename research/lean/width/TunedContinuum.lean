import TunedLog

/-!
# Uniform density lower bounds over a continuum of rates
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {ε C D : ℝ}


def density (k : ℕ) (ε : ℝ) := (coefficient * scale k ε)^(k-1)

theorem fee (hk : 2 ≤ k) : (((2:ℝ)^202)⁻¹)^(k-1) ≤ ((2:ℝ)^(100*k))⁻¹ / k := by
  have hk' : 0 < k := by omega
  have h₁ : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  rw [inv_pow,← pow_mul,← one_div,← one_div,div_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem payout (a : Valid k d) (he : 0 < ε) (he' : ε ≤ 1) (hr : rate k d < 32*ε) :
    density k ε ≤ normalized k d := by
  apply (pow_le_pow_left₀ (mul_nonneg coefficient_pos.le (scale_nn he he' k))
    (scale_bound a he he' hr) (k-1)).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (fee a.hk) (by positivity)

/-- A single block simultaneously forces clause count, occurrence, and the
same two conclusions on the original-only parts of projected pieces. -/
theorem continuum (hk : 2 ≤ k) (he : 0 < ε) (hc : ε ≤ limit k) :
    ∃ d, Valid k d ∧ ε ≤ rate k d ∧ rate k d < 32*ε ∧
      density k ε ≤ normalized k d ∧ Hard k d ε (density k ε) := by
  obtain ⟨d,_,a,h,_,h'⟩ := bracket (ready hk) he (hc.trans (start_rate hk))
  have hp := payout a he (hc.trans (limit_le a.positive)) h'
  exact ⟨d,a,h,h',hp,obstruction a h hp⟩

theorem bounds (hk : 2 ≤ k) (he : 0 < ε) (hc : ε ≤ limit k) :
    ¬ Feasible k ε (density k ε) ∧ Feasible k ε (Containers.occLimit k ε) := by
  obtain ⟨d,a,_,_,_,h⟩ := continuum hk he hc
  exact ⟨h.infeasible a.positive,upper_feasible hk he (hc.trans (limit_le a.positive))⟩

theorem full_cost (h : (k:ℝ) ≤ logarithm ε) (hk : 0 < k) :
    density k ε = (coefficient * Real.log (2/ε) / ε)^(k-1) := by
  rw [density,scale,min_eq_left h,logarithm]
  congr 1
  have h' : (k:ℝ) ≠ 0 := by positivity
  rw [mul_comm (Real.log _),mul_div_mul_left _ _ h',mul_div_assoc]

theorem discounted (h : logarithm ε ≤ k) :
    density k ε = (coefficient * logarithm ε^2 / (k*ε))^(k-1) := by
  rw [density,scale,min_eq_right h,sq,← mul_div_assoc]

theorem universal (hk : 2 ≤ k) (he : 0 < ε) (hc : ε ≤ limit k) (h : (k:ℝ) ≤ logarithm ε) :
    ∃ d, Valid k d ∧ Hard k d ε ((coefficient * Real.log (2/ε) / ε)^(k-1)) := by
  obtain ⟨d,a,_,_,_,ht⟩ := continuum hk he hc
  rw [full_cost h a.positive] at ht
  exact ⟨d,a,ht⟩

end
end Flagship.Tuned
