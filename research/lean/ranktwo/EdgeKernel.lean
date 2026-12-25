import EdgeSlope

/-!
# The function z divided by exp(z) minus one, continued at zero
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

/-- The exponential kernel, with its continuous value at zero. -/
def kernel (x : ℝ) : ℝ := if x = 0 then 1 else x / (exp x - 1)

/-- Even part of the kernel. -/
def evenPart (x : ℝ) : ℝ := kernel x + x / 2

def rate (t u : ℝ) : ℝ := kernel (t*u) / t

theorem kzero : kernel 0 = 1 := if_pos rfl

theorem keq (hx : 0 < x) : kernel x = x / (exp x - 1) := if_neg hx.ne'

theorem den (hx : 0 < x) : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)

theorem rates (ht : 0 < t) (hu : 0 < u) : rate t u = u / (exp (t*u) - 1) := by
  rw [rate,keq (mul_pos ht hu)]
  field_simp

theorem rate_id (ht : 0 < t) (hu : 0 ≤ u) :
    rate t u * (exp (t*u) - 1) = u := by
  rcases hu.eq_or_lt with rfl | hp
  · simp
  rw [rates ht hp,div_mul_cancel₀ _ (den (mul_pos ht hp)).ne']

theorem rate_pos (ht : 0 < t) (hu : 0 ≤ u) : 0 < rate t u := by
  rcases hu.eq_or_lt with rfl | hp
  · simp only [rate,mul_zero,kzero]; positivity
  rw [rates ht hp]
  exact div_pos hp (den (mul_pos ht hp))

theorem kcont : ContinuousOn kernel (Set.Ici 0) := by
  intro z hz
  rcases (show 0 ≤ z from hz).eq_or_lt with rfl|hz
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    unfold ContinuousWithinAt
    rw [kzero]
    have h := (hasDerivAt_exp 0).tendsto_slope_zero_right
    simp only [smul_eq_mul,zero_add,exp_zero] at h
    refine (show Filter.Tendsto (fun t => (t⁻¹ * (exp t - 1))⁻¹) _ _ from
      by simpa only [inv_one] using h.inv₀ one_ne_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [keq ht,mul_inv_rev,inv_inv,mul_comm,div_eq_mul_inv]
  have h : ContinuousAt (fun x : ℝ => x / (exp x - 1)) z :=
    continuousAt_id.div (continuous_exp.continuousAt.sub continuousAt_const) (den hz).ne'
  exact (h.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hz] with x hx using keq hx)).continuousWithinAt

theorem econt : ContinuousOn evenPart (Set.Ici 0) :=
  kcont.add (continuousOn_id.div_const 2)

def slope (x : ℝ) : ℝ := ((1-x)*exp x-1)/(exp x-1)^2

theorem kderiv (hx : 0 < x) : HasDerivAt kernel (slope x) x := by
  have h : HasDerivAt (fun y : ℝ => y / (exp y - 1)) (slope x) x := by
    convert (hasDerivAt_id' x).div ((hasDerivAt_exp x).sub_const 1) (den hx).ne' using 1 <;> try rfl
    unfold slope
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy using keq hy

theorem ederiv (hx : 0 < x) : HasDerivAt evenPart (slope x + 1/2) x :=
  (kderiv hx).add ((hasDerivAt_id' x).div_const 2)

theorem riccati (hx : 0 < x) :
    x * (slope x + 1/2) = evenPart x - evenPart x ^ 2 + x^2/4 := by
  rw [evenPart,keq hx,slope]
  have := den hx
  field_simp
  ring

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
