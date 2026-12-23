import WalkCurve

/-!
# Bounds on either side of the entropy rate
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

theorem mlimit (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => (M n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hm

theorem sqrt_over (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => √(M n:ℝ)/M n) atTop (𝓝 0) := by
  refine ((Real.tendsto_sqrt_atTop.comp (mlimit hm)).const_div_atTop 1).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  change 1 / √(M n:ℝ) = _
  have hs : 0 < √(M n:ℝ) := by positivity
  field_simp
  rw [sq_sqrt (by positivity)]

theorem growing (hm : Tendsto M atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 c))
    (ht : rate t < c) :
    Tendsto (fun n => log (R n) - ((M n:ℝ)*rate t + 2*t*√(M n:ℝ))) atTop atTop := by
  have h₀ := (h.sub_const (rate t)).sub ((sqrt_over hm).const_mul (2*t))
  rw [mul_zero,sub_zero] at h₀
  refine (h₀.pos_mul_atTop (sub_pos.mpr ht) (mlimit hm)).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  change (log (R n)/M n - rate t - 2*t*(√(M n:ℝ)/M n)) * M n = _
  field_simp
  ring

theorem paying (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 c))
    (ht : c < rate t) :
    Tendsto (fun n => (R n:ℝ)*exp (-(M n:ℝ)*rate t)) atTop (𝓝 0) := by
  have h₀ := (tendsto_const_nhds (x:=rate t)).sub h
  have h₁ := h₀.pos_mul_atTop (sub_pos.mpr ht) (mlimit hm)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0] with n hn hk
  change exp (-((rate t - log (R n)/M n) * M n)) = _
  rw [sub_mul,div_mul_cancel₀ _ (by positivity : (M n:ℝ) ≠ 0),neg_sub,sub_eq_add_neg,
    exp_add,exp_log (by positivity : (0:ℝ) < R n),neg_mul,mul_comm (rate t)]

theorem negligible (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 c))
    (ht : rate t < c) :
    Tendsto (fun n => penalty (M n) (R n) t) atTop (𝓝 0) := by
  have h₀ := Real.tendsto_exp_atTop.comp (growing hm h ht)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (h₀.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))).congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  change exp (-(1/2 * exp (log (R n) - ((M n:ℝ)*rate t + 2*t*√(M n:ℝ))))) = _
  rw [sub_eq_add_neg,exp_add,exp_log (by positivity : (0:ℝ) < R n),penalty,mul_left_comm]

theorem ceiling_limit (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 c))
    (ht : rate t < c) :
    Tendsto (fun n => relaxed (M n) (R n) t / M n) atTop (𝓝 (fraction t)) := by
  have h₀ := ((tendsto_const_nhds (x:=fraction t)).add
    ((sqrt_over hm).const_mul (3/2))).add ((negligible hm hr h ht).const_mul (tanh t/2))
  rw [mul_zero,mul_zero,add_zero,add_zero] at h₀
  refine h₀.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  rw [relaxed,normalized]
  field_simp

end
end Flagship.Containers.Routing.Half.Walk
