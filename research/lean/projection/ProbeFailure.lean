import RecordsCost

/-!
# Comparing rectangle failure to the second-moment guarantee
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

namespace Regime
variable (h : Regime ρ t w x y D)
include h

theorem intensity_product :
    t⁻¹*ρ*(1-10*ρ) ≤ intensity t⁻¹*intensity ρ*(1-8*ρ) := by
  have hp := h.pos
  have hq := inv_pos.mpr h.tp
  have hr : 0 ≤ 1-ρ := by linarith only [h.small]
  have hs : 0 ≤ 1-8*ρ := by linarith only [h.small]
  have h₁ : t⁻¹*(1-ρ) ≤ intensity t⁻¹ :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h.inv 1) hq.le).trans (intensity_ge hq.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul h₁ (intensity_ge hp.le)
    (mul_nonneg hp.le hr) (intensity_nn hq.le)) hs)
  have ht : 1-10*ρ ≤ (1-ρ)^2*(1-8*ρ) := by
    linarith only [mul_nonneg (sq_nonneg ρ) hs,sq_nonneg ρ]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_pos hq hp).le]

theorem down :
    ρ*barrier ρ t x y-intensity t⁻¹*intensity ρ*((1-8*ρ)*(t*x*(t*y))) ≤
      -(2*ρ^2)*(t*x*y) := by
  have hs := mul_le_mul_of_nonneg_right h.intensity_product
    (mul_pos (mul_pos h.tp h.xp) (mul_pos h.tp h.yp)).le
  have he : t⁻¹*ρ*(1-10*ρ)*(t*x*(t*y)) = ρ*(1-10*ρ)*(t*x*y) := by
    have ht := h.tp
    field_simp
  rw [he] at hs
  unfold barrier
  linarith only [hs]

theorem overhead :
    (t*x+t*y)*Real.log 2 + 28*t ≤ 2*ρ^2*(t*x*y) := by
  have hx := mul_le_mul_of_nonneg_left h.first (sq_nonneg ρ)
  have hy := mul_le_mul_of_nonneg_left h.second (sq_nonneg ρ)
  have hx' := le_mul_of_one_le_right h.tp.le h.x1
  have hy' := le_mul_of_one_le_right h.tp.le h.y1
  have hs : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_of_le_one_right (by linarith only [hx',hy',h.many] : 0 ≤ t*x+t*y) hs,
    hx',hy',h.many,mul_le_mul_of_nonneg_left (h.square.trans hx) (mul_pos h.tp h.yp).le,
    mul_le_mul_of_nonneg_left (h.square.trans hy) (mul_pos h.tp h.xp).le]

theorem failure {L R : Type} [Fintype L] [Fintype R] (hL : size L = t*x) (hR : size R = t*y) :
    Real.exp (failRate L R ρ (barrier ρ t x y) t⁻¹ ρ) ≤ 1/(16*surcharge t w^4) := by
  rw [failRate,size_prod,hL,hR,h.surge,← Real.exp_nat_mul,le_div_iff₀ (by positivity)]
  have ht : (16:ℝ) ≤ Real.exp 4 := by
    simpa [show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  push_cast
  linarith only [h.many,h.down,h.overhead]

end Regime

end
end Robust
