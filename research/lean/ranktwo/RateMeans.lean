import RateUpperOrder

/-!
# Two differential bounds in the midpoint coordinate
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

def middle (t : ℝ) := (t + rebate t)/2
def halfGap (t : ℝ) := (t - rebate t)/2
def sat (t : ℝ) := 1 - exp (-t)
def pace (t : ℝ) := exp t / (2*exp t-1)

theorem pace_pos (ht : 0 ≤ t) : 0 < pace t :=
  div_pos (exp_pos _) (by linarith [Real.one_le_exp_iff.mpr ht])

theorem d_middle (ht : 0 ≤ t) : HasDerivAt middle (pace t) t := by
  convert ((hasDerivAt_id' t).add (rebate_d ht)).div_const 2 using 1 <;> try rfl
  unfold pace
  have h : 0 < 2*exp t-1 := by linarith [Real.one_le_exp_iff.mpr ht]
  have h₁ : 0 < exp t * 2 - 1 := by linarith
  field_simp
  ring

theorem d_half (ht : 0 ≤ t) : HasDerivAt halfGap (sat t*pace t) t := by
  convert ((hasDerivAt_id' t).sub (rebate_d ht)).div_const 2 using 1 <;> try rfl
  unfold pace sat
  have h : 0 < 2*exp t-1 := by linarith [Real.one_le_exp_iff.mpr ht]
  rw [exp_neg]
  have h₁ : 0 < exp t * 2 - 1 := by linarith
  field_simp
  ring

theorem d_sat (ht : 0 ≤ t) : HasDerivAt sat ((1-(sat t)^2)*pace t) t := by
  convert ((hasDerivAt_id' t).neg.exp).const_sub 1 using 1 <;> try rfl
  unfold pace sat
  have h : 0 < 2*exp t-1 := by linarith [Real.one_le_exp_iff.mpr ht]
  simp only [Pi.neg_apply,exp_neg]
  have h₁ : 0 < exp t * 2 - 1 := by linarith
  field_simp
  ring

theorem sat_upper (ht : 0 ≤ t) : sat t ≤ middle t := by
  apply sub_nonneg.mp
  apply up (F:=fun s => middle s - sat s) (g:=fun s => sat s^2*pace s)
    ht (by simp [middle,sat,rebate0])
  · intro s hs
    convert (d_middle hs).sub (d_sat hs) using 1 <;> try rfl
    ring
  intro s hs
  exact mul_nonneg (sq_nonneg _) (pace_pos hs).le

theorem sat_lower (ht : 0 ≤ t) : middle t-middle t^3/3 ≤ sat t := by
  apply sub_nonneg.mp
  apply up (F:=fun s => sat s - (middle s-middle s^3/3))
    (g:=fun s => (middle s^2 - sat s^2)*pace s) ht (by simp [middle,sat,rebate0])
  · intro s hs
    have h := d_middle hs
    convert (d_sat hs).sub (h.sub ((h.pow 3).div_const 3)) using 1 <;> try rfl
    ring
  intro s hs
  have hv : 0 ≤ sat s := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv (sat_upper hs) _)) (pace_pos hs).le

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
