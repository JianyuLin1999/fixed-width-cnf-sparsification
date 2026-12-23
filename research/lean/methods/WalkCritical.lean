import WalkBracket

/-!
# Different unscaled limits once empty rows have nonvanishing probability
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

theorem zero_limit (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => zero (M n)) atTop (𝓝 0) := by
  simpa only [zero,one_div,inv_pow,Function.comp_def] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).comp hm

theorem survival_limit (hm : Tendsto M atTop atTop)
    (h : Tendsto (fun n => vacancy (M n) (R n)) atTop (𝓝 c)) :
    Tendsto (fun n => survival (M n) (R n)) atTop (𝓝 (exp (-c))) := by
  have hl := (h.div ((tendsto_const_nhds (x:=(1:ℝ))).sub (zero_limit hm))
    (by norm_num : (1:ℝ)-0 ≠ 0)).neg.rexp
  rw [sub_zero,div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h.neg.rexp ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn
    exact (live_bounds hn _).1
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  exact (live_bounds hn _).2

theorem excess_limit (hm : Tendsto M atTop atTop)
    (hc : 0 < c) (h : Tendsto (fun n => vacancy (M n) (R n)) atTop (𝓝 c)) :
    Tendsto (fun n => (M n:ℝ) * exp (-(M n*vacancy (M n) (R n)))) atTop (𝓝 0) := by
  have h₀ := (mlimit hm).atTop_mul_pos hc h
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h₀).div h hc.ne'
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [h.eventually_const_lt hc] with n hn
  simp only [Function.comp_def,pow_one,Pi.div_apply]
  field_simp

theorem critical (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hc : 0 < c) (h : Tendsto (fun n => vacancy (M n) (R n)) atTop (𝓝 c)) :
    Tendsto (fun n => threshold (M n) (R n)) atTop (𝓝 0) ∧
    Tendsto (fun n => capacity (M n) (R n)) atTop (𝓝 (exp (-c))) := by
  have hs := survival_limit hm h
  have hh := hs.mul ((tendsto_const_nhds (x:=(1:ℝ))).add (excess_limit hm hc h))
  rw [add_zero,mul_one] at hh
  have hd : Tendsto (fun n => gap (M n) (R n)) atTop (𝓝 (-log c)) := by
    refine (h.log hc.ne').neg.congr' ?_
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    rw [vacancy,←vacancies _ hn,log_exp,neg_neg]
  have hl := polynomial hm hr (hd.div_atTop (tendsto_log_atTop.comp (mlimit hm)))
  rw [max_self] at hl
  refine ⟨hl,tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hh ?_ ?_⟩
  · filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0] with n hn hk
    exact (near_single hn hk).1
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0] with n hn hk
  exact (near_single hn hk).2

end
end Flagship.Containers.Routing.Half.Walk
