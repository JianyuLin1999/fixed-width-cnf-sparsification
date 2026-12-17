import FixedBudgetTails

/-!
# Simultaneous small error of recall and exponentially smaller precision
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

namespace Regime
variable (h : Regime ρ t w x y D)
include h

theorem strong_gap_exp :
    capacity ρ t x y + (t*x*y-tilt t D*barrier ρ t x y)+4+24*t <
    probesNeeded ρ t w x y * (-(ρ^4/4096)*(t*w^2)) := by
  have hh := mul_pos (mul_pos h.tp h.xp) h.yp
  have he : (1-12*ρ)*Real.log (2*D)+1 ≤ ρ*Real.log t := by
    linarith only [mul_nonneg h.pos.le h.logD,h.separation]
  unfold capacity tilt barrier
  linarith only [mul_le_mul_of_nonneg_right he hh.le,h.reserve,h.exact_paid,h.many,
    mul_le_mul_of_nonneg_right h.sep hh.le,hh]

theorem strong_gap {a : ℝ} (ha' : 0 ≤ a) (ha : a ≤ Real.exp (capacity ρ t x y)) :
    a * (2*Real.exp (sparseRate ρ t*Real.exp (tilt t D)*(2*(D*(t*x*y))) - tilt t D*barrier ρ t x y)) <
      accuracy ρ t w ^ probesNeeded ρ t w x y * (1/(8*surcharge t w^4)) := by
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.sparse_le
    (Real.exp_pos (tilt t D)).le) (show 0 ≤ 2*(D*(t*x*y)) from
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) (mul_pos (mul_pos h.tp h.xp) h.yp).le))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub hh le_rfl)) (by norm_num)) ha') ?_
  rw [h.tilt_exp,← mul_div_assoc,mul_one,h.surge,← Real.exp_nat_mul,lt_div_iff₀ (by positivity),
    accuracy,← Real.exp_nat_mul]
  have he : (16:ℝ) ≤ Real.exp 4 := by
    simpa [show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
  let e := t*x*y - tilt t D*barrier ρ t x y
  push_cast
  calc
    _ = a * Real.exp e * 16 * Real.exp (24*t) := by
      unfold e
      rw [show 24*t = 4*(6*t) by ring]
      ring
    _ ≤ Real.exp (capacity ρ t x y) * Real.exp e * Real.exp 4 * Real.exp (24*t) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) he (by norm_num) (by positivity)
    _ < _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_lt_exp]
      exact h.strong_gap_exp

end Regime

end
end Robust
