import WalkBridge
import WalkBoundary

/-!
# Bounds on the normalized price on either side of the logarithmic window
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

theorem upper_budget (hm : Tendsto M atTop atTop)
    (hg : Tendsto (fun n => gap (M n) (R n)) atTop atTop) :
    Tendsto (fun n => Gates.budget (M n) (Gates.penalty (M n) (R n)) *
      (1/gap (M n) (R n))) atTop (𝓝 1) := by
  refine Gates.budget_limit (D:=fun n => Gates.penalty (M n) (R n)) hm
    (hg.const_div_atTop 1) ?_
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add (hg.const_div_atTop 3)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with n hn
  rw [Gates.penalty,max_eq_left hn.le,mul_one_div,add_div,div_self hn.ne']

theorem either (hm : 0 < m) (hr : 0 < r) (hl : 8 ≤ log m)
    (hg : 8 ≤ gap m r) (hw : 8 ≤ width m r)
    (hb : gap m r ≤ log m^2 →
      log m * threshold m r ≤ Gates.budget m (Gates.penalty m r)) :
    (1-1/width m r-log 2/gap m r) / (1+log (width m r)/width m r) ≤
      scaled threshold m r ∧
    scaled threshold m r ≤ max
      (Gates.budget m (Gates.penalty m r) * (1/gap m r)) (1+4/log m) := by
  have hp : 0 < gap m r := by linarith
  have hf : 0 < width m r := by linarith
  have hn := log_nonneg (show 1 ≤ width m r by linarith)
  have hh : width m r ≤ log m := log_le_log (by positivity)
    (div_le_self (Nat.cast_nonneg _) (by linarith))
  constructor
  · unfold scaled
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (width_lower hm hr hp (by linarith)) hf.le) hp.le)
    field_simp
  rcases le_or_gt (gap m r) (log m^2) with h|h
  · refine le_max_of_le_left ?_
    rw [mul_one_div,scaled,mul_comm]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hh (nonnegative hm hr)).trans (hb h)) hp.le
  have h₁ : log m ≤ gap m r := by nlinarith
  refine le_max_of_le_right ((squeeze hm hr hg h₁ hw (A:=threshold) le_rfl
    (below hm hr)).2.trans ?_)
  refine add_le_add le_rfl ?_
  rw [←mul_div_assoc,div_le_div_iff₀ hp (by linarith : 0 < log m)]
  nlinarith only [h]

end Middle

end
end Flagship.Containers.Routing.Half.Walk
