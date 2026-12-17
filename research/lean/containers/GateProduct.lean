import GateScalar

/-!
# How a pair of disjoint factors composes under a common exponent
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem scale_both (hx : 1 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : chance c = chance a * chance b) :
    chance (c*x) ≤ chance (a*x) * chance (b*x) := by
  have hu : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hv : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  have hw : Real.exp (-c) + Real.exp (-a) * Real.exp (-b) =
      Real.exp (-a) + Real.exp (-b) := by unfold chance at h; linarith
  have hh := convex_pair (convexOn_rpow hx) (by positivity)
    (mul_le_of_le_one_right (Real.exp_pos _).le hv)
    (mul_le_of_le_one_left (Real.exp_pos _).le hu) hw
  rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le] at hh
  rw [chance_exp,chance_exp,chance_exp]
  linarith

theorem scale_small (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : chance c = chance a * chance b) :
    chance (c*(x*y)) ≤ chance (a*x) * chance (b*y) := by
  have hh := scale_one hx hx' (chance_nn hb) (chance_top b).le h.le
  rw [mul_comm (chance (a*x))] at hh
  rw [←mul_assoc,mul_comm (chance (a*x))]
  exact scale_one hy hy' (chance_nn (mul_nonneg ha hx)) (chance_top _).le hh

theorem scale_mixed (hx : 0 ≤ x) (hy : 1 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : chance c = chance a * chance b) :
    chance (c * min x y) ≤ chance (a*x) * chance (b*y) := by
  rcases le_total x 1 with hx' | hx'
  · rw [min_eq_left (hx'.trans hy)]
    apply (scale_one hx hx' (chance_nn hb) (chance_top _).le h.le).trans
    exact mul_le_mul_of_nonneg_left (chance_increasing (le_mul_of_one_le_right hb hy))
      (chance_nn (mul_nonneg ha hx))
  apply (scale_both (le_min hx' hy) ha hb h).trans
  exact mul_le_mul (chance_increasing (mul_le_mul_of_nonneg_left (min_le_left x y) ha))
    (chance_increasing (mul_le_mul_of_nonneg_left (min_le_right x y) hb))
    (chance_nn (mul_nonneg hb (le_min hx (zero_le_one.trans hy)))) (chance_nn (mul_nonneg ha hx))



end
end Flagship.Containers.Routing
