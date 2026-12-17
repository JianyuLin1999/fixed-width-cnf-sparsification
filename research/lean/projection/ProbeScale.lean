import BlockPower
import PatternBound

/-!
# Probe parameters with a constant multiple of the expected incidence count
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

structure Regime (ρ t w x y : ℝ) (D : ℕ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1/100
  many : 1 ≤ t
  slots : 0 < w
  large : 4096 ≤ ρ^3*w
  first : w ≤ x
  second : w ≤ y
  ratio : 1 ≤ ρ*D
  economy : Real.log x ≤ ρ^2*D*w/128
  separation : Real.log (2*D)+1 ≤ ρ*Real.log t

def price (ρ w x y : ℝ) := ρ^3*w^2/(512*x*y)
def cut (ρ t w : ℝ) := Real.exp (-(ρ/32)*(t*w))
def spreadCost (ρ t w : ℝ) := Real.exp (-(ρ/16)*(t*w))
def probesNeeded (ρ t w x y : ℝ) := ⌈2*Real.log t / price ρ w x y⌉₊
def optionTest (ρ t w x y : ℝ) (D X Y : ℕ) : Test where
  B := D*Y
  C := D*X
  J := D*(t*x*y)
  ρ := ρ
  θ := ρ*w/(8*y)
  η := ρ/8*(t*w)
  β := spreadCost ρ t w
  χ := price ρ w x y
  v := probesNeeded ρ t w x y
  τ := cut ρ t w
  π := cut ρ t w

def barrier (ρ t x y : ℝ) := (1-12*ρ)*(t*x*y)
def tilt (t : ℝ) (D : ℕ) := Real.log t - Real.log (2*D)
def blockRate (w : ℝ) := 6/w
def surcharge (t w : ℝ) := Real.exp (blockRate w*(t*w))
def capacity (ρ t x y : ℝ) := (1-20*ρ)*(t*x*y)*Real.log t

namespace Regime
variable (h : Regime ρ t w x y D)
include h

theorem tp : 0 < t := zero_lt_one.trans_le h.many
theorem xp : 0 < x := h.slots.trans_le h.first
theorem yp : 0 < y := h.slots.trans_le h.second

theorem one : ρ ≤ 1 := h.small.trans (by norm_num)

theorem square : 4096 ≤ ρ^2*w := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.pos.le h.one
    (by decide : 2 ≤ 3)) h.slots.le
  exact h.large.trans hh

theorem sw : 4096 ≤ ρ*w := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.pos.le h.one
    (by decide : 1 ≤ 2)) h.slots.le
  simpa only [pow_one] using h.square.trans hh

theorem wp : 4096 ≤ w := h.sw.trans (mul_le_of_le_one_left h.slots.le h.one)
theorem x1 : 1 ≤ x := le_trans (by linarith only [h.wp] : 1 ≤ w) h.first
theorem y1 : 1 ≤ y := le_trans (by linarith only [h.wp] : 1 ≤ w) h.second

theorem D1 : (1:ℝ) ≤ D := h.ratio.trans (mul_le_of_le_one_left (by positivity) h.one)
theorem Dp : 0 < D := by exact_mod_cast (by linarith only [h.D1] : (0:ℝ) < D)
theorem logD : 0 ≤ Real.log (2*D) := Real.log_nonneg (by linarith only [h.D1])
theorem sep : 1 ≤ ρ*Real.log t := by linarith only [h.separation,h.logD]
theorem logt : 1 ≤ Real.log t := h.sep.trans
  (mul_le_of_le_one_left (Real.log_nonneg h.many) h.one)

theorem inv : t⁻¹ ≤ ρ := by
  rw [inv_eq_one_div,div_le_iff₀ h.tp]
  exact h.sep.trans (mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_sub_one_of_pos h.tp]) h.pos.le)

theorem nonneg : 0 ≤ tilt t D := by
  have hh := mul_le_of_le_one_left (Real.log_nonneg h.many) h.one
  unfold tilt
  linarith only [h.separation,hh]

theorem maxCost : 0 < price ρ w x y ∧ price ρ w x y ≤ 1 := by
  have hp := h.pos
  have hx := h.xp
  have hy := h.yp
  have hw := h.slots
  unfold price
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  have hh : ρ^3 ≤ 1 := pow_le_one₀ hp.le h.one
  linarith only [mul_le_of_le_one_left (sq_nonneg w) hh,
    mul_le_mul h.first h.second hw.le hx.le,sq_nonneg w]
end Regime

end
end Robust
