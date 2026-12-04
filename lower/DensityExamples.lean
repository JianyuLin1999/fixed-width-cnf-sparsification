import DensitySparsification

/-! Exact numerical consequences of the finite density tradeoff. -/
namespace Phase3.DensityExamples

/-- Compare a rational exponential rate to a rational base using a single
strict inequality of natural numbers. -/
private theorem compare_logs {a b j d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (certificate : 2^j*b^d < a^d) :
    (j:ℝ)/d < Real.logb 2 ((a:ℝ)/b) := by
  have pa : 0 < (a:ℝ)/(b:ℝ) := by positivity
  have pd : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_contra! bad
  have base : (a:ℝ)/b ≤ (2:ℝ)^((j:ℝ)/d) := by
    calc
      _ = (2:ℝ)^(Real.logb 2 ((a:ℝ)/b)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) pa).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) bad
  have result := pow_le_pow_left₀ pa.le base d
  have pow_eq : ((2:ℝ)^((j:ℝ)/d))^d = (2:ℝ)^j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    simp [pd]
  rw [div_pow,pow_eq] at result
  have bound := (div_le_iff₀ (by positivity : 0 < (b:ℝ)^d)).mp result
  exact (not_lt_of_ge (show a^d ≤ 2^j*b^d by exact_mod_cast bound)) certificate

private theorem first_certificate : (3:ℝ)/25 < Real.logb 2 ((288:ℝ)/265) :=
  compare_logs (a:=288) (b:=265) (j:=3) (d:=25) (by decide) (by decide) (by decide) (by decide)

/-- An integer scale m supplies C > (3/2)*m^2 throughout the range
100*m*epsilon ≤ 1. The same exact power comparison works at every scale. -/
theorem scaled {m : ℕ} {C ε : ℝ} (hm : 0 < m) (small : 100*(m:ℝ)*ε ≤ 1)
    (hyp : DensityRate.SparsifiesAt 3 C ε) : (3/2:ℝ)*(m:ℝ)^2 < C := by
  by_contra! bound
  have room : (3:ℝ)*C ≤ (1-23/32)*((4*m:ℕ):ℝ)^(3-1) := by
    push_cast
    norm_num
    nlinarith only [bound]
  have hr := DensitySparsification.rate_fraction (k:=3) (h:=4*m) (θ:=23/32)
    (by norm_num) (by omega) (by norm_num) room hyp
  norm_num at hr
  linarith only [hr,small,first_certificate]

/-- One percent exponent budget in width three. -/
theorem one_percent {C : ℝ} (hyp : DensityRate.SparsifiesAt 3 C (1/100)) : (3/2:ℝ) < C := by
  simpa using scaled (m:=1) (by decide) (by norm_num) hyp

/-- One per mille exponent budget in width three. -/
theorem one_per_mille {C : ℝ} (hyp : DensityRate.SparsifiesAt 3 C (1/1000)) : (150:ℝ) < C := by
  convert scaled (m:=10) (by decide) (by norm_num) hyp using 1
  norm_num

end Phase3.DensityExamples
