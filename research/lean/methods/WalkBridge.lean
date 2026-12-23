import WalkHeight

/-!
# Matching prices when the logarithmic distance dominates log m but is sublinear
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
namespace Middle
variable {M R : ℕ → ℕ}

theorem normalized (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hl : Tendsto (fun n => level (M n) (R n)) atTop atTop)
    (hu : Tendsto (fun n => (M n:ℝ)/gap (M n) (R n)) atTop atTop)
    {A : ℕ → ℕ → ℝ} (hb : ∀ m r, 0 < m → 0 < r →
      threshold m r ≤ A m r ∧ A m r ≤ capacity m r) :
    Tendsto (fun n => scaled A (M n) (R n)) atTop (𝓝 1) := by
  have ht := tendsto_log_atTop.comp (mlimit hm)
  have hw : Tendsto (fun n => width (M n) (R n)) atTop atTop := tendsto_log_atTop.comp hu
  have hg : Tendsto (fun n => gap (M n) (R n)) atTop atTop := by
    refine (hl.atTop_mul_atTop₀ ht).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 1] with n hn
    exact levels hn _
  have ha := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (hw.const_div_atTop 1)).sub (hg.const_div_atTop (log 2))
  have hd := (tendsto_const_nhds (x:=(1:ℝ))).add (slow_log hw)
  rw [add_zero] at hd
  have h₁ := ha.div hd (by norm_num)
  rw [sub_zero,sub_zero,div_one] at h₁
  have hi : Tendsto (fun n => log (M n)/gap (M n) (R n)) atTop (𝓝 0) := by
    simpa only [level,Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp hl
  have h₂ := (tendsto_const_nhds (x:=(1:ℝ))).add (hi.const_mul 4)
  rw [mul_zero,add_zero] at h₂
  have hp : ∀ᶠ n in atTop, log (M n) ≤ gap (M n) (R n) := by
    filter_upwards [hg.eventually_gt_atTop 0,hi.eventually_le_const zero_lt_one] with n hn hk
    exact (div_le_one hn).mp hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
      hg.eventually_ge_atTop 8,hp,hw.eventually_ge_atTop 8] with n hn hk hc hs ht
    exact (squeeze hn hk hc hs ht (hb _ _ hn hk).1 (hb _ _ hn hk).2).1
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
    hg.eventually_ge_atTop 8,hp,hw.eventually_ge_atTop 8] with n hn hk hc hs ht
  exact (squeeze hn hk hc hs ht (hb _ _ hn hk).1 (hb _ _ hn hk).2).2

theorem bridge (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hl : Tendsto (fun n => level (M n) (R n)) atTop atTop)
    (hu : Tendsto (fun n => (M n:ℝ)/gap (M n) (R n)) atTop atTop) :
    Tendsto (fun n => scaled threshold (M n) (R n)) atTop (𝓝 1) ∧
    Tendsto (fun n => scaled capacity (M n) (R n)) atTop (𝓝 1) :=
  ⟨normalized hm hr hl hu (A:=threshold) (fun _ _ hm hr => ⟨le_rfl,below hm hr⟩),
   normalized hm hr hl hu (A:=capacity) (fun _ _ hm hr => ⟨below hm hr,le_rfl⟩)⟩

end Middle

end
end Flagship.Containers.Routing.Half.Walk
