import WalkJump

/-!
# The staircase for one edge and its gap from the uniform threshold
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
namespace Single
variable {j : ℕ} {M R : ℕ → ℕ}

theorem ceiling (hm : 0 < m) (hr : 0 < r) (hj : 2*log m ≤ r * rare m j) :
    capacity m r ≤ (j:ℝ)*survival m r + 1/m := by
  refine (upper hm hr j).trans (add_le_add le_rfl ?_)
  have hu := (all_rare m r j).trans (exp_le_exp.mpr (neg_le_neg hj))
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_eq ?_
  have h₀ : (0:ℝ) < m := by exact_mod_cast hm
  rw [exp_neg,two_mul,exp_add,exp_log h₀]
  field_simp

theorem stairs (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => level (M n) (R n)) atTop (𝓝 c))
    (hl : (j:ℝ) < c) (hu : c < j+1) :
    Tendsto (fun n => capacity (M n) (R n)) atTop (𝓝 ((j:ℝ)+1)) := by
  have hl' : Tendsto (fun n => (j+1:ℝ)*(1-R n*rare (M n) j)) atTop (𝓝 ((j:ℝ)+1)) := by
    simpa only [sub_zero,mul_one] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (no_atom hm hr h hl)).const_mul (j+1:ℝ)
  have hu' : Tendsto (fun n => (j+1:ℝ) + 1/M n) atTop (𝓝 ((j:ℝ)+1)) := by
    simpa only [add_zero] using ((mlimit hm).const_div_atTop 1).const_add (j+1:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu' ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0] with n hn hk
    exact aggregate hn hk j
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
    many_atoms hm hr h (show c < (↑(j+1:ℕ):ℝ) by simpa using hu)] with n hn hk ht
  have hh := ceiling hn hk ht
  rw [Nat.cast_add,Nat.cast_one] at hh
  exact hh.trans (add_le_add (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by linarith [zero_le hn]) (sub_le_self _ (zero_pos _).le))) le_rfl)

theorem separation (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => level (M n) (R n)) atTop (𝓝 c))
    (hl : (j:ℝ) < c) (hu : c < j+1) :
    Tendsto (fun n => capacity (M n) (R n) - threshold (M n) (R n))
      atTop (𝓝 ((j:ℝ)+1-c)) := by
  have ha := polynomial hm hr h
  rw [max_eq_left ((Nat.cast_nonneg j).trans hl.le)] at ha
  exact (stairs hm hr h hl hu).sub ha

end Single

end
end Flagship.Containers.Routing.Half.Walk
