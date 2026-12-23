import WalkLate
import WalkCritical

/-!
# Matching the lower coefficient up to an additive unit
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

theorem reserve_continuous {f : ℕ → ℝ} (hc : 0 < c) (h : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n => reserve (f n)) atTop (𝓝 (reserve c)) := by
  have hp : 0 < 1-exp (-c) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  exact (((tendsto_const_nhds (x:=(1:ℝ))).sub h.neg.rexp).log hp.ne').neg

theorem small_change (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => perRow (M n)) atTop (𝓝 0) := by
  have ht := (zero_limit hm).mul (overhead hm 1).rexp
  rw [zero_mul] at ht
  exact ht

theorem correction (hm : Tendsto M atTop atTop)
    (h : Tendsto (fun n => vacancy (M n) (R n)) atTop (𝓝 c)) :
    Tendsto (fun n => corrected (M n) (R n)) atTop (𝓝 c) := by
  have ht := (h.mul (overhead hm 1).rexp).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (small_change hm)) (by norm_num)
  simp only [exp_zero,mul_one,sub_zero,div_one,vacancy,mul_assoc] at ht
  exact ht

theorem time_price (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => late (M n)/log (M n)) atTop (𝓝 1) := by
  have ht := tendsto_log_atTop.comp (mlimit hm)
  have hs := (tendsto_const_nhds (x:=(1:ℝ))).add (slow_log ht)
  rw [add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply] at hn ⊢
  rw [late,add_div,div_self hn.ne']

theorem lower_rate (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hc : 0 < c) (h : Tendsto (fun n => vacancy (M n) (R n)) atTop (𝓝 c))
    (ha : a < reserve c) :
    ∀ᶠ n in atTop, a < log (M n) * threshold (M n) (R n) := by
  have hs := reserve_continuous hc (correction hm h)
  have ht := tendsto_log_atTop.comp (mlimit hm)
  have hh := hs.div (time_price hm) (by norm_num)
  rw [div_one] at hh
  have hu : Tendsto (fun n => late (M n)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [ht.eventually_ge_atTop 1] with n hn
    exact le_add_of_nonneg_right (Real.log_nonneg hn)
  filter_upwards [hh.eventually_const_lt ha,hm.eventually_gt_atTop 1,hr.eventually_gt_atTop 0,
    (small_change hm).eventually_lt_const zero_lt_one,hu.eventually_gt_atTop 0,
    hs.eventually_le_const (show reserve c < reserve c+1 by linarith),
    hu.eventually_ge_atTop (reserve c+1)] with n hx hn hk hp hd h₁ h₂
  have hl := lower_boundary hn hk hp hd (h₁.trans h₂)
  have hs' : 0 < log (M n) := log_pos (by exact_mod_cast hn)
  refine lt_of_lt_of_le hx ?_
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div,mul_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl hs'.le

end
end Flagship.Containers.Routing.Half.Walk
