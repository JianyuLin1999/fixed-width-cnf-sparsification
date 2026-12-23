import WalkLogs

/-!
# Logarithmic asymptotics when empty rows are abundant
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

theorem supercritical (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hv : Tendsto (fun n => vacancy (M n) (R n)) atTop atTop)
    (h : Tendsto (fun n => log (log (M n)) / vacancy (M n) (R n)) atTop (𝓝 0))
    {A : ℕ → ℕ → ℝ} (hb : ∀ m r, 0 < m → 0 < r →
      threshold m r ≤ A m r ∧ A m r ≤ capacity m r) :
    Tendsto (fun n => -log (A (M n) (R n)) / vacancy (M n) (R n)) atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (zero_limit hm)
  rw [sub_zero] at hh
  have hu := ((tendsto_const_nhds (x:=(1:ℝ))).div hh (by norm_num)).add
    (((hv.const_div_atTop (log 16)).add h).add (slow_log hv))
  rw [div_one,add_zero,add_zero,add_zero] at hu
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (hv.const_div_atTop (log 2))
  rw [sub_zero] at hl
  have hall := (tendsto_log_atTop.comp (mlimit hm)).eventually_ge_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
      hall,hv.eventually_ge_atTop 1] with n hn hk ht hh
    exact (high_bounds hn hk ht hh (hb _ _ hn hk).1 (hb _ _ hn hk).2).1
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
    hall,hv.eventually_ge_atTop 1] with n hn hk ht hh
  simpa only [add_div,Pi.div_apply] using (high_bounds hn hk ht hh (hb _ _ hn hk).1 (hb _ _ hn hk).2).2

theorem log_limit (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hv : Tendsto (fun n => vacancy (M n) (R n)) atTop atTop)
    (h : Tendsto (fun n => log (log (M n)) / vacancy (M n) (R n)) atTop (𝓝 0)) :
    Tendsto (fun n => -log (threshold (M n) (R n)) / vacancy (M n) (R n)) atTop (𝓝 1) ∧
    Tendsto (fun n => -log (capacity (M n) (R n)) / vacancy (M n) (R n)) atTop (𝓝 1) :=
  ⟨supercritical hm hr hv h (A:=threshold) (fun _ _ hm hr => ⟨le_rfl,below hm hr⟩),
   supercritical hm hr hv h (A:=capacity) (fun _ _ hm hr => ⟨below hm hr,le_rfl⟩)⟩

end
end Flagship.Containers.Routing.Half.Walk
