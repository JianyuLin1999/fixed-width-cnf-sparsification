import WalkScaled

/-!
# An exact unnormalized limit throughout the polynomial window
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

def positiveLevel (m r : ℕ) := max (level m r) 0

theorem from_below (hm : 1 < m) (hr : 0 < r) :
    positiveLevel m r - (1+log 2)/log m ≤ threshold m r := by
  rw [sub_le_iff_le_add,positiveLevel]
  refine max_le (sub_le_iff_le_add.mp (level_floor hm hr)) ?_
  refine add_nonneg (nonnegative (by omega) hr) ?_
  have hp := log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  exact div_nonneg (by linarith only [log_two_gt_d9]) hp.le

theorem overhead (hm : Tendsto M atTop atTop) (c : ℝ) :
    Tendsto (fun n => c/log (M n)) atTop (𝓝 0) :=
  (Real.tendsto_log_atTop.comp (mlimit hm)).const_div_atTop c

theorem central (hm : Tendsto M atTop atTop)
    (h : Tendsto (fun n => positiveLevel (M n) (R n)) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, gap (M n) (R n) ≤ log (M n)^2 := by
  have ht := tendsto_log_atTop.comp (mlimit hm)
  filter_upwards [ht.eventually_ge_atTop (c+1),ht.eventually_gt_atTop 0,
    h.eventually_le_const (show c < c+1 by linarith)] with n hn hp hh
  rw [sq]
  exact (div_le_iff₀ hp).mp ((le_max_left _ _).trans (hh.trans hn))

theorem top_price (hm : Tendsto M atTop atTop)
    (h : Tendsto (fun n => positiveLevel (M n) (R n)) atTop (𝓝 c)) :
    Tendsto (fun n => Gates.budget (M n) (Gates.penalty (M n) (R n)) *
      (1/log (M n))) atTop (𝓝 c) := by
  refine Gates.budget_limit (D:=fun n => Gates.penalty (M n) (R n)) hm (overhead hm 1) ?_
  have ht := h.add (overhead hm 3)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 1] with n hn
  have hp := log_pos (show (1:ℝ) < M n by exact_mod_cast hn)
  rw [Gates.penalty,mul_one_div,add_div,positiveLevel,level]
  rcases le_or_gt (gap (M n) (R n)) 0 with hl|hl
  · rw [max_eq_right hl,zero_div,max_eq_right (div_nonpos_of_nonpos_of_nonneg hl hp.le)]
  rw [max_eq_left hl.le,max_eq_left (div_nonneg hl.le hp.le)]

theorem one_side (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => positiveLevel (M n) (R n)) atTop (𝓝 c)) (hd : c < d) :
    ∀ᶠ n in atTop, threshold (M n) (R n) < d := by
  filter_upwards [hm.eventually_gt_atTop 1,central hm h,Gates.holds hm hr,
    (top_price hm h).eventually_lt_const hd] with n hn hg hh hu
  rw [mul_one_div] at hu
  have hp := log_pos (show (1:ℝ) < M n by exact_mod_cast hn)
  exact lt_of_le_of_lt ((le_div_iff₀ hp).mpr (by rw [mul_comm];exact (hh hg).2)) hu

theorem transition (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => positiveLevel (M n) (R n)) atTop (𝓝 c)) :
    Tendsto (fun n => threshold (M n) (R n)) atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨?_,fun _ hd => one_side hm hr h hd⟩
  intro d hd
  have hl := h.sub (overhead hm (1+log 2))
  rw [sub_zero] at hl
  filter_upwards [hm.eventually_gt_atTop 1,hr.eventually_gt_atTop 0,
    hl.eventually_const_lt hd] with n hn hk hs
  exact hs.trans_le (from_below hn hk)

theorem polynomial (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => level (M n) (R n)) atTop (𝓝 c)) :
    Tendsto (fun n => threshold (M n) (R n)) atTop (𝓝 (max c 0)) :=
  transition hm hr (h.max tendsto_const_nhds)

end
end Flagship.Containers.Routing.Half.Walk
