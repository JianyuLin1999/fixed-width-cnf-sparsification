import GateCurve

/-!
# A two-variable cost for a forbidden pair of independent events
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Pair
variable {a b c d t u x y z : ℝ}

/-- Log loss when two sites of intensities x and y cannot both occur. -/
def F (x y : ℝ) : ℝ := - Real.log (1 - chance x * chance y)

theorem pos (hx : 0 ≤ x) : 0 < 1 - chance x * chance y := by
  exact sub_pos.mpr ((mul_le_of_le_one_right (chance_nn hx) (chance_top y).le).trans_lt
    (chance_top x))

theorem law (hx : 0 ≤ x) (y : ℝ) :
    Real.exp (-F x y) = Real.exp (-x) + chance x * Real.exp (-y) := by
  rw [F,neg_neg,Real.exp_log (pos hx)]
  unfold chance
  ring

theorem both (hx : 0 ≤ x) (y : ℝ) : chance (F x y) = chance x * chance y := by
  rw [chance,F,neg_neg,Real.exp_log (pos hx),sub_sub_cancel]

theorem nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ F x y :=
  neg_nonneg.mpr (Real.log_nonpos (pos hx).le
    (sub_le_self _ (mul_nonneg (chance_nn hx) (chance_nn hy))))

@[simp] theorem left_zero (y : ℝ) : F 0 y = 0 := by simp [F,chance]
@[simp] theorem right_zero (x : ℝ) : F x 0 = 0 := by simp [F,chance]

theorem diagonal (x : ℝ) : F x x = rateCurve 2 x := by
  rw [rateCurve,pow_two,F]

theorem compare : chance x ≤ chance y ↔ x ≤ y := by
  simp only [chance,sub_le_sub_iff_left,Real.exp_le_exp,neg_le_neg_iff]

theorem ray (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z) :
    F x y * z ≤ F (x*z) (y*z) := by
  rw [←compare,both (mul_nonneg hx (by linarith))]
  exact scale_both hz hx hy (both hx y)

theorem chord (hx : 0 ≤ x) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    F x y * z ≤ F x (y*z) := by
  rw [←compare,both hx,mul_comm (chance x)]
  apply scale_one hz hz' (chance_nn hx) (chance_top x).le
  rw [both hx,mul_comm]

theorem symm (x y : ℝ) : F x y = F y x := by
  rw [F,F,mul_comm]

theorem le_right (hx : 0 ≤ x) (hy : 0 ≤ y) : F x y ≤ y := by
  rw [←compare,both hx]
  exact mul_le_of_le_one_left (chance_nn hy) (chance_top _).le

theorem add (hx : 0 ≤ x) (y : ℝ) (hz : 0 ≤ z) :
    F (x+z) y = F x y + F z (y-F x y) := by
  apply neg_injective
  apply Real.exp_injective
  rw [neg_add,Real.exp_add,law (add_nonneg hx hz),law hz, mul_add,
    mul_left_comm (Real.exp (-F x y)),← Real.exp_add _ (-(y-F x y)),law hx]
  rw [show -F x y + -(y-F x y) = -y by ring]
  unfold chance
  rw [neg_add,Real.exp_add]
  ring

end Pair
end
end Flagship.Containers.Routing
