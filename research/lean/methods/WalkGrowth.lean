import WalkEnvelope

/-!
# Parameters of the finite bound along every diverging sequence
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

theorem slow_log {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun n => log (f n) / f n) atTop (𝓝 0) := by
  refine ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_log_atTop.comp h)).congr' ?_
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def,pow_one,exp_neg,exp_log hn,div_eq_mul_inv]

namespace Gates

theorem size_conditions (hm : Tendsto M atTop atTop) :
    ∀ᶠ n in atTop, 8 ≤ log (M n) ∧ log (M n)/2 ≤ base (log (M n)) ∧
      log (M n)^5 ≤ M n := by
  have h := tendsto_log_atTop.comp (mlimit hm)
  have ha := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp h
  filter_upwards [h.eventually_ge_atTop 8,(slow_log h).eventually_le_const
    (by norm_num : (0:ℝ) < 1/10),ha.eventually_le_const zero_lt_one,
    (mlimit hm).eventually_gt_atTop 0] with n hl hs ht hn
  change 8 ≤ log (M n) at hl
  change log (log (M n)) / log (M n) ≤ 1/10 at hs
  change (log (M n))^5 * exp (-log (M n)) ≤ 1 at ht
  change (0:ℝ) < M n at hn
  rw [exp_neg,exp_log hn,←div_eq_mul_inv] at ht
  have he := (div_le_iff₀ (show 0 < log (M n) by linarith)).mp hs
  exact ⟨hl,by unfold base;linarith,(div_le_one hn).mp ht⟩

theorem bases (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => base (log (M n))/log (M n)) atTop (𝓝 1) := by
  have ht := tendsto_log_atTop.comp (mlimit hm)
  have hs := (tendsto_const_nhds (x:=(1:ℝ))).sub ((slow_log ht).const_mul 5)
  rw [mul_zero,sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply] at hn ⊢
  rw [base,sub_div,div_self (ne_of_gt hn),mul_div_assoc]

theorem negligible (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => log (M n) * remainder (M n)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (mlimit hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [(mlimit hm).eventually_ge_atTop 1] with n hn
    exact mul_nonneg (log_nonneg hn) (by unfold remainder;positivity)
  filter_upwards [(mlimit hm).eventually_gt_atTop 0] with n hn
  change log (M n)*((M n:ℝ)*exp (-(M n:ℝ))) ≤ (M n:ℝ)^2*exp (-(M n:ℝ))
  rw [←mul_assoc,sq]
  gcongr
  exact (Real.log_le_sub_one_of_pos hn).trans (by linarith)

end Gates

end
end Flagship.Containers.Routing.Half.Walk
