import EdgeSlope

/-!
# The quadratic comparison for times up to two
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def reserve (t : ℝ) := t^2*(28-11*t)/(288*(1+t))

theorem reserve_nn (ht : 0 < t) (ht' : t ≤ 2) : 0 ≤ reserve t := by
  have : 0 < 28-11*t := by linarith
  unfold reserve
  positivity

theorem reserve_id (ht : 0 < t) :
    (1-t/12)*t*(1+t/4)/(6*(1+t)) = t/6*(1-t/4) - reserve t := by
  unfold reserve
  field_simp
  ring

theorem reserve_test (ht : 0 < t) (ht' : t ≤ 2) :
    (t*(5-2*t)/24)^2 ≤ (1-t^2/6)*(reserve t-t^2/10000) := by
  have he : 3 ≤ 93 - 81*t + 20*t^2 - t^3 := by
    have hp := sub_nonneg.mpr ht'
    linarith only [show 0 ≤ 13*(2-t) + 14*(2-t)^2 + (2-t)^3 by positivity]
  have hh : (t*(5-2*t)/24)^2 + t^2/10000 ≤ (1-t^2/6)*reserve t := by
    unfold reserve
    field_simp
    linarith only [he,ht']
  linarith only [hh,show 0 ≤ t^4 by positivity]

theorem quadratic (ht : 0 < t) (ht' : t ≤ 2) (x y : ℝ) :
    0 ≤ (1-t^2/6)/4*(y-x)^2 - t*(5-2*t)/24*y*(y-x) + (reserve t-t^2/10000)*y^2 := by
  have ha : 0 < 1-t^2/6 := by nlinarith
  have h := mul_le_mul_of_nonneg_right (reserve_test ht ht') (sq_nonneg y)
  have he := sq_nonneg ((1-t^2/6)/2*(y-x) - (t*(5-2*t)/24)*y)
  apply nonneg_of_mul_nonneg_left _ ha
  linarith only [h,he]

theorem local_square (ht : 0 < t) (ht' : t ≤ 2) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hy : 0 < y) (hd : y ≤ t/2) :
    t^2/20000*(x+y) ≤ (x-y)^2/(2*(x+y)) + t/24*(x-y) + t/6*(x-x^2/2) -
      (1-t/12)*t*(1+t/4)/(6*(1+t))*y := by
  rw [reserve_id ht]
  rcases le_total x y with h|h
  · have ha : (x-y)^2 / 4 ≤ (x-y)^2/(2*(x+y)) * y := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (x-y))]
    apply le_of_mul_le_mul_right _ hy
    linarith only [ha,quadratic ht ht' x y,
      mul_nonneg (mul_nonneg (sq_nonneg t) hy.le) (sub_nonneg.mpr h),
      mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hd)) (sq_nonneg x)]
  have ha : 0 ≤ (x-y)^2/(2*(x+y)) := by positivity
  have hb : t^2/20000*(x-y) ≤ t/24*(x-y) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr h)
  have hh : t^2/10000 ≤ reserve t := by
    have hp : 0 < 1-t^2/6 := by nlinarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans (reserve_test ht ht')) hp)
  have hc : y-y^2/2 ≤ x-x^2/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-x-y by linarith)]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hh hy.le,
    mul_le_mul_of_nonneg_left hc ht.le,
    mul_nonneg (mul_nonneg ht.le hy.le) (sub_nonneg.mpr hd)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
