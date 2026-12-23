import WalkUniform

/-!
# The worst-case first correction is attained by a single base edge
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

theorem ratio_limit (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 0)) :
    Tendsto (fun n => ratio (M n) (R n)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n => 1/width (R n)^2) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by norm_num : 2 ≠ 0)] using
      ((width_limit hr).const_div_atTop 1).pow 2
  have hu : Tendsto (fun n => 1+1/width (R n)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add hi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (correction_limit hm hr h) hu ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 1] with n h₁ h₂
    exact (squeeze h₁ h₂).1
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 1] with n h₁ h₂
  exact (squeeze h₁ h₂).2

theorem premium_limit (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 0)) :
    Tendsto (fun n => ((M n:ℝ)/(2*threshold (M n) (R n))-1) / √(2*log (R n)/M n))
      atTop (𝓝 1) := by
  have hc := ratio_limit hm hr h
  have hz : Tendsto (fun n => √(2*log (R n)/M n)) atTop (𝓝 0) := by
    simpa [←mul_div_assoc] using (h.const_mul 2).sqrt
  have hd : Tendsto (fun n => 1-ratio (M n) (R n)*√(2*log (R n)/M n))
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
  have he' : 1-ratio (M n) (R n)*√(2*log (R n)/M n) =
      2*threshold (M n) (R n)/M n := by
    rw [he,ratio]
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  rw [he'] at hn''
  have hp : threshold (M n) (R n) ≠ 0 := fun h₀ => by simp [h₀] at hn''
  rw [Pi.div_apply,he',he,ratio]
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

end
end Flagship.Containers.Routing.Half.Walk
