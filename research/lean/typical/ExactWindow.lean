import WindowLaw

/-!
# The exact-cover threshold at the first jump

The explicit algebraic constant is certified between consecutive
millionths. The converse and the construction use the same constant.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Packing Filter Links Tables Ranks Profile
open scoped Classical Topology
noncomputable section
variable {b ρ : ℝ} {M : ℕ → ℕ}

def critical := 1 - (Real.sqrt (1/2) + Real.sqrt (5/8)) / 2

theorem zero_limit (hb : 1 ≤ b) : value b 0 = cap b := by
  have hh : 1 ≤ residual b 0 :=
    le_trans (by norm_num : (1:ℝ) ≤ 1-2*0) ((le_max_right _ _).trans (le_max_right _ _))
  rw [value,le_antisymm (residual_le hb le_rfl) hh,one_pow,mul_one]

theorem two_cap : cap 2 = 1/2 := by
  rw [cap_coefficient,coefficient_zero,show -(Real.log 2/2)*2 = -Real.log 2 by ring,
    Real.exp_neg,Real.exp_log (by norm_num),one_div]

theorem exact_floor : floorX 2 = Real.sqrt (1/2) := by
  have hh := floor_value 2
  rw [two_cap] at hh
  have he : floorX 2^2 = 1/2 := by linarith
  rw [← he,Real.sqrt_sq (floor_pos 2).le]

theorem exact_last : last 2 (floorX 2) = Real.sqrt (5/8) := by
  have ht : 1 < factor 2 := by
    have hx := factor_sq 2
    rw [two_cap] at hx
    nlinarith [factor_ge 2]
  have hs := factor_active ht
  rw [two_cap] at hs
  have hf := floor_value 2
  rw [two_cap] at hf
  have he : (factor 2*floorX 2)^2 = 5/8 := by
    rw [mul_pow,hs]
    linarith only [hf]
  have hp := mul_pos (zero_lt_one.trans ht) (floor_pos 2)
  have hl : factor 2*floorX 2 ≤ 1 := by nlinarith
  rw [last,min_eq_right hl,← he,Real.sqrt_sq hp.le]

theorem threshold_iff (ρ : ℝ) : value 2 ρ = 1/4 ↔ critical ≤ ρ := by
  rw [plateau_iff,demand,exact_last,exact_floor,need,critical]

theorem critical_bounds : 251161/1000000 < critical ∧ critical < 251162/1000000 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/8)
  have h₁ : 7071067/10000000 < Real.sqrt (1/2) := by
    nlinarith [Real.sqrt_nonneg (1/2)]
  have h₂ : Real.sqrt (1/2) < 7071068/10000000 := by nlinarith
  have h₃ : 7905694/10000000 < Real.sqrt (5/8) := by
    nlinarith [Real.sqrt_nonneg (5/8)]
  have h₄ : Real.sqrt (5/8) < 7905695/10000000 := by nlinarith
  unfold critical
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem exact_plateau (hρ : critical ≤ ρ) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2)))
    (hr : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 ρ)) :
    Sharp 2 M (fun _ => 0) (1/4) := by
  rw [← (threshold_iff ρ).mpr hρ]
  exact exact_law (by linarith [critical_bounds.1]) hM hlog hr

end
end Typical.FirstWindow
