import WalkPassage

/-!
# The uniform leading price across the entire sublinear gap
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

namespace Middle

theorem continuous_scale (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hg : Tendsto (fun n => gap (M n) (R n)) atTop atTop)
    (hu : Tendsto (fun n => (M n:ℝ)/gap (M n) (R n)) atTop atTop) :
    Tendsto (fun n => scaled threshold (M n) (R n)) atTop (𝓝 1) := by
  have hw : Tendsto (fun n => width (M n) (R n)) atTop atTop := tendsto_log_atTop.comp hu
  have ha := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (hw.const_div_atTop 1)).sub (hg.const_div_atTop (log 2))
  have hd := (tendsto_const_nhds (x:=(1:ℝ))).add (slow_log hw)
  rw [add_zero] at hd
  have h₁ := ha.div hd (by norm_num)
  rw [sub_zero,sub_zero,div_one] at h₁
  have h₂ := (upper_budget hm hg).max
    ((tendsto_const_nhds (x:=(1:ℝ))).add (overhead hm 4))
  rw [add_zero,max_self] at h₂
  have hh := (Gates.holds hm hr).and (Gates.size_conditions hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
      hg.eventually_ge_atTop 8,hw.eventually_ge_atTop 8,hh] with n hn hk h₃ h₄ h
    exact (either hn hk h.2.1 h₃ h₄ (fun hx => (h.1 hx).2)).1
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
    hg.eventually_ge_atTop 8,hw.eventually_ge_atTop 8,hh] with n hn hk h₃ h₄ h
  exact (either hn hk h.2.1 h₃ h₄ (fun hx => (h.1 hx).2)).2

end Middle

end
end Flagship.Containers.Routing.Half.Walk
