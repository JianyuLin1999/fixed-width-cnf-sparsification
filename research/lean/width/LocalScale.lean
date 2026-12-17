import Restore

/-!
Numerical gap used by the second moment and rescue estimates. The growth
comparison starts at a small fixed exponent and proceeds by induction.
-/

namespace Flagship.Restore

private theorem exponential_bound {n : ℕ} (hn : 20 ≤ n) :
    160 * ((n : ℝ) + 1)^2 < (2 : ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hr : (20 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ (2 : ℝ) n, Nat.cast_succ]
    nlinarith [sq_nonneg ((n : ℝ) - 20)]

/-- A convenient strict gap on the scale of individual coordinates. -/
theorem factor_bound {k : ℕ} (hk : 2000 ≤ k) :
    40 * (k : ℝ)^2 * factor k < (2 : ℝ)^k := by
  let n := k / 2
  have hn : 20 ≤ n := by unfold n; omega
  have hu : (k : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
    exact_mod_cast (show k ≤ 2*(n+1) by unfold n; omega)
  have hl : 2 * (n : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 2*n ≤ k by unfold n; omega)
  have hsq : 40 * (k : ℝ)^2 < (2 : ℝ)^n := by
    calc
      _ ≤ 40 * (2 * ((n : ℝ) + 1))^2 := by gcongr
      _ = 160 * ((n : ℝ) + 1)^2 := by ring
      _ < _ := exponential_bound hn
  calc
    _ < (2 : ℝ)^n * factor k := mul_lt_mul_of_pos_right hsq (factor_pos k)
    _ ≤ _ := by
      unfold factor
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg k (α := ℝ)]

/-- The sum of the extraction and rescue errors is strictly below rho squared. -/
theorem local_scale {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hmin : 1 / (4 * (k : ℝ)) ≤ ρ) (hk : 2000 ≤ k) :
    factor k * (2 * (k : ℝ) * ρ / (2 : ℝ)^k) +
      4 * ρ * factor k * (2 / (2 : ℝ)^(2*k)) * k < ρ^2 := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hmin
  have hf := factor_pos k
  have hx : 10 * (k : ℝ) * factor k / (2 : ℝ)^k < 1 / (4 * k) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [factor_bound hk]
  have hpow : (2 : ℝ)^k ≤ (2 : ℝ)^(2*k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ factor k * (2 * (k : ℝ) * ρ / (2 : ℝ)^k) +
        4 * ρ * factor k * (2 / (2 : ℝ)^k) * k := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_right _ hkp.le
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hρ) hf.le)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    _ = ρ * (10 * (k : ℝ) * factor k / (2 : ℝ)^k) := by ring
    _ < ρ^2 := by rw [sq]; exact mul_lt_mul_of_pos_left (hx.trans_le hmin) hp

/-- Integer form of the lower bound for the number of slots. -/
theorem slots_lower {k : ℕ} (hk : 2000 ≤ k) : k ≤ 2000 * (k / 1000) := by omega

theorem slots_lower_real {k : ℕ} (hk : 2000 ≤ k) :
    (k : ℝ) / 2000 ≤ ((k / 1000 : ℕ) : ℝ) := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2000)).mpr
  rw [mul_comm]
  exact_mod_cast slots_lower hk

end Flagship.Restore
