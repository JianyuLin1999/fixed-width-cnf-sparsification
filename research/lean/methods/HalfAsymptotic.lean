import HalfCritical

/-!
# The first correction to the reciprocal price and to the price itself
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real Filter Topology

theorem width_limit {R : ℕ → ℕ} (hr : Tendsto R atTop atTop) :
    Tendsto (fun n => width (R n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hr)).const_mul_atTop (by norm_num : (0:ℝ) < 2))

variable {M R : ℕ → ℕ}

theorem correction_limit (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 0)) :
    Tendsto (fun n => correction (M n) (R n)) atTop (𝓝 1) := by
  have hw := width_limit hr
  have hi : Tendsto (fun n => 1/width (R n)^2) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by norm_num : 2 ≠ 0)] using
      (hw.const_div_atTop 1).pow 2
  have hl : Tendsto (fun n => 1-log (R n)/M n-8/width (R n)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub h).sub (hw.const_div_atTop 8)
  have hu : Tendsto (fun n => 1+1/width (R n)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add hi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 1,
      hw.eventually_gt_atTop 4] with n hn hn' hn''
    have h₀ := (critical hn hn' hn'').1
    rw [width_sq hn',mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at h₀
    exact h₀
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 1] with n hn hn'
  exact correction_upper hn hn'

theorem premium_limit (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 0)) :
    Tendsto (fun n => ((M n:ℝ)/(2*capacity (M n) (R n))-1) / √(2*log (R n)/M n))
      atTop (𝓝 1) := by
  have hc := correction_limit hm hr h
  have hz : Tendsto (fun n => √(2*log (R n)/M n)) atTop (𝓝 0) := by
    simpa [←mul_div_assoc] using (h.const_mul 2).sqrt
  have hd : Tendsto (fun n => 1-correction (M n) (R n)*√(2*log (R n)/M n))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hc.mul hz)
  have hu := hc.div hd (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at hu
  apply hu.congr'
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 1,
    hd.eventually_ne (by norm_num : (1:ℝ) ≠ 0)] with n hn hn' hn''
  have hw := width_pos hn'
  have hs : 0 < √(M n:ℝ) := by positivity
  have he : √(2*log (R n)/M n) = width (R n)/√(M n:ℝ) :=
    sqrt_div (mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hn'.le))) _
  have he' : 1-correction (M n) (R n)*√(2*log (R n)/M n) =
      2*capacity (M n) (R n)/M n := by
    rw [he,correction]
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  rw [he'] at hn''
  have hp : capacity (M n) (R n) ≠ 0 := fun h₀ => by simp [h₀] at hn''
  rw [Pi.div_apply,he',he,correction]
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

end
end Flagship.Containers.Routing.Half
