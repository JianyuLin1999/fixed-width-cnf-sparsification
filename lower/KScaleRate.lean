import KScale

/-! Complete analytic conversion from an eventual sequence of exact finite
block rates to the optimal logarithmic lower bound at small epsilon. -/
namespace FixedWidthKernel.Scale
open Filter

/-- Once c log C ≥ 1, the exponent loss forces a logarithm of 1/ε and
then its (k-1)th power. The only external facts here are elementary
properties of real powers and logarithms. -/
theorem invert_rate (e : ℕ) (ep : 0<e) (c C ε : ℝ) (c0 : 0<c)
    (C0 : 0<C) (he : 0<ε) (he1 : ε≤1) (large : 1≤c*Real.log C)
    (rate : c*Real.log C ≤ ε*C^(1/(e:ℝ))) :
    (c*(e:ℝ))^e*(Real.log (1/ε)/ε)^e ≤ C := by
  have ed : 0<(e:ℝ) := by exact_mod_cast ep
  have linv : 1/ε ≤ C^(1/(e:ℝ)) := (div_le_iff₀ he).2 (by linarith only [large,rate])
  have logle := Real.log_le_log (by positivity : 0<1/ε) linv
  rw [Real.log_rpow C0] at logle
  have logge : (e:ℝ)*Real.log (1/ε) ≤ Real.log C := by
    rw [one_div_mul_eq_div] at logle
    have := (le_div_iff₀ ed).mp logle
    linarith only [this]
  have base : c*(e:ℝ)*(Real.log (1/ε)/ε) ≤ C^(1/(e:ℝ)) := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ he).2
    nlinarith only [mul_le_mul_of_nonneg_left logge c0.le,rate]
  have logpos := Real.log_nonneg (show 1≤1/ε from (le_div_iff₀ he).2 (by linarith))
  have fin := pow_le_pow_left₀ (by positivity) base e
  rw [←Real.rpow_mul_natCast C0.le,show 1/(e:ℝ)*(e:ℝ)=1 by field_simp,Real.rpow_one,
      mul_pow] at fin
  exact fin

/-- Generic predicate P C ε is the feasibility assertion in an application.
Quantitative constants z and eps0 depend on k and on the uniform discrete
rate proof, independent of C and ε. No monotonicity of P is required. -/
theorem from_discrete (k : ℕ) (hk : 2≤k) (P : ℝ→ℝ→Prop) (K : ℝ) (K0 : 0<K)
    (rate : ∀ᶠ u : ℕ in atTop, ∀ C ε : ℝ, 0<ε → C≤(budget k u:ℝ) → P C ε →
      Real.log (((k-1:ℕ):ℝ)*u/k) ≤ K*ε*(height k u:ℝ)) :
    ∃ z eps0 : ℝ, 0<z ∧ 0<eps0 ∧ ∀ C ε : ℝ, 0<ε → ε≤eps0 → P C ε →
      z*(Real.log (1/ε)/ε)^(k-1) ≤ C := by
  obtain ⟨B,b,B0,b0,interp⟩:=interpolation k hk
  obtain ⟨m,hm⟩:=eventually_atTop.mp rate
  obtain ⟨low,hlow⟩:=eventually_atTop.mp (interp (max m 2))
  let e := k-1
  have ep : 0<e := by dsimp [e];omega
  let c := b/(K*B)
  have c0 : 0<c := by dsimp [c]; positivity
  let cutoff := max low (Real.exp (1/c))
  have above := le_max_right low (Real.exp (1/c))
  have cut0 : 0<cutoff := (Real.exp_pos _).trans_le above
  have lc := Real.log_le_log (Real.exp_pos _) above
  rw [Real.log_exp] at lc
  have large : 1≤c*Real.log cutoff := by
    have := (div_le_iff₀ c0).mp lc
    linarith only [this]
  have cutlog : 0<Real.log cutoff := (by positivity : 0<1/c).trans_le lc
  obtain ⟨u0,mu0,bu0,_height,lg0⟩:=hlow cutoff (le_max_left ..)
  have u0p : 0<u0 := by omega
  have h0 : 0<(height k u0:ℝ) := by
    exact_mod_cast (pow_pos u0p (k+12))
  let entry := (b*Real.log cutoff)/(2*K*(height k u0:ℝ))
  have entry0 : 0<entry := by dsimp [entry];positivity
  refine ⟨(c*(e:ℝ))^e,min 1 entry,by positivity,lt_min (by norm_num) entry0,?_⟩
  intro C ε he he0 enough
  have small : ε≤entry := he0.trans (min_le_right ..)
  have cutC : cutoff≤C := by
    by_contra! hh
    have ru := hm u0 (by omega) C ε he (hh.le.trans bu0) enough
    have rc := (le_div_iff₀ (show 0<2*K*(height k u0:ℝ) by positivity)).mp small
    nlinarith only [lg0,ru,rc,mul_pos b0 cutlog]
  have C0 : 0<C := cut0.trans_le cutC
  have loglarge := mul_le_mul_of_nonneg_left (Real.log_le_log cut0 cutC) c0.le
  apply invert_rate e ep c C ε c0 C0 he (he0.trans (min_le_left ..)) (large.trans loglarge)
  obtain ⟨u,mu,bu,hbound,lbound⟩:=hlow C ((le_max_left ..).trans cutC)
  have realRate:=hm u (by omega) C ε he bu enough
  have move:=mul_le_mul_of_nonneg_left hbound (mul_pos K0 he).le
  change b/(K*B)*Real.log C ≤ _
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos K0 B0)).2
  nlinarith only [lbound,realRate,move]

/-- Direct interface to a base-two exact-cover rate from the product block.
The 24k coefficient and the actual integer budget are the ones in the paper. -/
theorem from_discrete_logb (k : ℕ) (hk : 2≤k) (P : ℝ→ℝ→Prop)
    (rate : ∀ᶠ u : ℕ in atTop, ∀ C ε : ℝ, 0<ε → C≤(budget k u:ℝ) → P C ε →
      Real.logb 2 (((k-1:ℕ):ℝ)*u/k) ≤ 24*(k:ℝ)*ε*(height k u:ℝ)) :
    ∃ z eps0 : ℝ, 0<z ∧ 0<eps0 ∧ ∀ C ε : ℝ, 0<ε → ε≤eps0 → P C ε →
      z*(Real.log (1/ε)/ε)^(k-1) ≤ C := by
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply from_discrete k hk P (24*(k:ℝ)*Real.log 2) (by positivity)
  filter_upwards [rate] with u hr
  intro C ε he bound feasible
  have h := hr C ε he bound feasible
  rw [Real.logb] at h
  have := (div_le_iff₀ log2).mp h
  linarith only [this]

end FixedWidthKernel.Scale
