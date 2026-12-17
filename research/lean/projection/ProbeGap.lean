import ProbeFailure

/-!
# The probability gap at the leading logarithmic coefficient
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

namespace Regime
variable (h : Regime ρ t w x y D)
include h

theorem tilt_exp :
    t⁻¹*Real.exp (tilt t D)*(2*(D*(t*x*y))) = t*x*y := by
  have ht := h.tp
  have hd := h.Dp
  rw [tilt,Real.exp_sub,Real.exp_log ht,Real.exp_log (by positivity)]
  field_simp

theorem reserve :
    28*t < 2*ρ*(t*x*y)*Real.log t := by
  have h₁ : 28 < 2*x := by linarith only [h.wp,h.first]
  have h₂ := mul_lt_mul_of_pos_right h₁ h.tp
  have h₃ := le_mul_of_one_le_right (mul_pos h.tp h.xp).le h.y1
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h.sep (mul_pos (mul_pos h.tp h.xp) h.yp).le]

theorem gap_exp :
    capacity ρ t x y + (t*x*y-tilt t D*barrier ρ t x y)+4+24*t <
    probesNeeded ρ t w x y * (-(ρ/32)*(t*w)) := by
  have hh := mul_pos (mul_pos h.tp h.xp) h.yp
  have he : (1-12*ρ)*Real.log (2*D)+1 ≤ ρ*Real.log t := by
    linarith only [mul_nonneg h.pos.le h.logD,h.separation]
  unfold capacity tilt barrier
  linarith only [mul_le_mul_of_nonneg_right he hh.le,h.reserve,h.paid,h.many,
    mul_le_mul_of_nonneg_right h.sep hh.le,hh]

theorem gap {a : ℝ} (ha : a ≤ Real.exp (capacity ρ t x y)) :
    a * (2*Real.exp (t⁻¹*Real.exp (tilt t D)*(2*(D*(t*x*y))) - tilt t D*barrier ρ t x y)) <
      cut ρ t w ^ probesNeeded ρ t w x y * (1/(8*surcharge t w^4)) := by
  rw [h.tilt_exp,← mul_div_assoc,mul_one,h.surge,← Real.exp_nat_mul,lt_div_iff₀ (by positivity),
    cut,← Real.exp_nat_mul]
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
      exact h.gap_exp

end Regime

end
end Robust
