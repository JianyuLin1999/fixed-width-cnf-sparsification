import ProbeScale

/-!
# Controlling the sample size and the cost of the probes
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

namespace Regime
variable (h : Regime ρ t w x y D)
include h

theorem lower :
    2*Real.log t ≤ probesNeeded ρ t w x y * price ρ w x y := by
  rw [← div_le_iff₀ h.maxCost.1]
  exact Nat.le_ceil _

theorem upper :
    probesNeeded ρ t w x y * price ρ w x y ≤ 3*Real.log t := by
  have hp := h.maxCost.1
  have hl := Real.log_nonneg h.many
  have hv := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.log t/price ρ w x y by positivity)
  have ht := mul_le_mul_of_nonneg_right hv.le hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at ht
  unfold probesNeeded
  linarith only [ht,h.maxCost.2,h.logt]

theorem paid :
    probesNeeded ρ t w x y * (ρ/32*(t*w)) ≤ ρ*(t*x*y)*Real.log t := by
  have h₁ := h.upper
  have ht := h.tp
  have hx := h.xp
  have hy := h.yp
  have hp := h.pos
  have hw := h.slots
  unfold price at h₁
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h₁
  have hl := Real.log_nonneg h.many
  apply le_of_mul_le_mul_right _ (show 0 < 32*ρ^2*w by positivity)
  have h₂ : 1536 ≤ 32*ρ^3*w := by linarith only [h.large]
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ t*x*y*Real.log t)]

theorem sampled :
    2*((t*x)*(t*y))*Real.exp (-(probesNeeded ρ t w x y:ℝ)*price ρ w x y) ≤ D*(t*x*y) := by
  have ht := h.tp
  have hx := h.xp
  have hy := h.yp
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [h.lower] : -(probesNeeded ρ t w x y:ℝ)*price ρ w x y ≤ -(2*Real.log t)))
    (by positivity)) ?_
  rw [Real.exp_neg,two_mul (Real.log t),Real.exp_add,Real.exp_log ht]
  have hm : 2 ≤ t := by linarith only [h.logt,Real.log_le_sub_one_of_pos ht]
  calc
    _ = 2*x*y := by field_simp
    _ ≤ t*x*y := by gcongr
    _ ≤ _ := le_mul_of_one_le_left (by positivity) h.D1

theorem low_exp : blockRate w ≤ ρ/8 := by
  rw [blockRate,div_le_iff₀ h.slots]
  linarith only [h.sw]

theorem surge : surcharge t w = Real.exp (6*t) := by
  unfold surcharge blockRate
  have hw := h.slots
  congr 1
  field_simp

theorem small_beta :
    128*surcharge t w ^ 7*Real.exp (-(ρ/4)*(t*w)) ≤ spreadCost ρ t w ^ 2 := by
  rw [h.surge,spreadCost,← Real.exp_nat_mul,← Real.exp_nat_mul,← mul_assoc,
    mul_assoc (128:ℝ),← Real.exp_add]
  have h₁ : 128 ≤ Real.exp (7:ℝ) := by
    simpa [show (2:ℝ)^7=128 by norm_num] using pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 7
  refine le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [h.many,mul_le_mul_of_nonneg_left h.sw h.tp.le]

end Regime

end
end Robust
