import TunedSmall

/-!
# A sufficient cutoff, a necessary cutoff, and a quantitative failure at k inverse to the k
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {ε C D : ℝ}


theorem tiny {b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hl : 1 ≤ Real.log k)
    (hb' : Real.log b ≤ Real.log k) (hz : 1 ≤ ceilingScale b k)
    (he : 0 < ε) (he' : ε ≤ inversePower k (ceilingScale b k)) :
    ε ≤ 1 ∧ Containers.occLimit k ε ≤ ((1+393216/b)/ε)^k := by
  have hp : 0 < k := by omega
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hp
  obtain ⟨x,hx,h⟩ := inverse_repr hp (zero_lt_one.trans_le hz) he he'
  have hx₀ : 1 ≤ x := hz.trans hx
  have hx' : 0 < x := zero_lt_one.trans_le hx₀
  have he₁ : ε ≤ 1 := by
    rw [h,inversePower]
    exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hx₀) |>.trans_eq one_div_one
  refine ⟨he₁,?_⟩
  have hs := ceiling_price hk hb hl hb' hx
  rw [← h] at hs
  let A := 1+393216/b
  have hA : 1 ≤ A := by unfold A; exact le_add_of_nonneg_right (by positivity)
  have hA' := zero_lt_one.trans_le hA
  have ht : 65536*k*logarithm ε ≤ A*x := by
    unfold A
    field_simp
    linarith only [hs,mul_pos hb hx']
  have h' := log_pos he he₁
  have h₂ : x^(k-1) ≤ 1/ε := by
    rw [h,inversePower,one_div_one_div]
    exact pow_le_pow_right₀ hx₀ (by omega)
  rw [Containers.occLimit]
  change (65536*k*logarithm ε/ε)^(k-1) / k ≤ (A/ε)^k
  refine (div_le_self (by positivity) hk').trans ?_
  rw [div_pow,div_pow]
  have h₃ : (65536*k*logarithm ε)^(k-1) ≤ A^k * (1/ε) := by
    refine (pow_le_pow_left₀ (by positivity) ht (k-1)).trans ?_
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hA (by omega)) h₂ (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right h₃ (by positivity)).trans_eq ?_
  rw [← div_eq_mul_one_div,div_div,← pow_succ',Nat.sub_add_cancel hp]

theorem sufficient {η : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ k : ℕ in atTop, η k ≤ inversePower k (ceilingScale b k)) : Window η := by
  refine ⟨1+393216/b,by positivity,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,eventually_ge_atTop 2,ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (Real.log b),ht.eventually_ge_atTop (1/b)] with k h hk hl hb' hc
  change 1 ≤ Real.log k at hl
  change 1/b ≤ Real.log k at hc
  have hz : 1 ≤ ceilingScale b k := by
    have hh : 1 ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
    unfold ceilingScale
    have h₁ := (div_le_iff₀ hb).mp hc
    linarith only [h₁,mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ Real.log k*b)]
  intro ε he he'
  obtain ⟨he₁,hg⟩ := tiny hk hb hl hb' hz he (he'.trans h)
  obtain ⟨P,hP,hp⟩ := upper_feasible hk he he₁
  refine ⟨P,hP,?_⟩
  filter_upwards [hp] with n hn
  intro F hf
  obtain ⟨M,G,hM,hc',hw⟩ := hn F (fun C hC => ((hf.1 C hC).1).le)
  exact ⟨M,G,fun i => (hw i).1,hc',hM,fun i =>
    Or.inl ((hw i).2.trans (mul_le_mul_of_nonneg_left hg (by positivity)))⟩

theorem no_inverse (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ¬Fits k (inversePower k k) C := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 10041,ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (4*C/coefficient)] with k hk hl h₀
  change 4*C/coefficient ≤ Real.log k at h₀
  intro h
  have h' := base_price hk hl le_rfl hc h
  linarith only [h',mul_le_mul_of_nonneg_right ((div_le_iff₀ coefficient_pos).mp h₀)
    (Nat.cast_nonneg (α:=ℝ) k)]

end
end Flagship.Tuned
