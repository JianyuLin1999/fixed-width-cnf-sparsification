import RateBounds

/-!
# Sixth-order cancellation in the sampling bound
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

theorem algebraic_cancel {q : ℝ} (hu : 0 ≤ u) (h₀ : 0 ≤ q)
    (h₁ : q ≤ 1) (h₂ : 1-q ≤ u^2/6) (h₃ : q*u+q^3*u^3/12 ≤ x) :
    q*u^2 - x^2 ≤ u^6/12 := by
  have hx := pow_le_pow_left₀ (by positivity : 0 ≤ q*u+q^3*u^3/12) h₃ 2
  have hq : 1-q^3 ≤ u^2/2 := by
    linarith only [h₂,mul_nonneg (sq_nonneg (1-q)) (show 0 ≤ q+2 by linarith)]
  have ha := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ q*u^2 by positivity)
  have hb := mul_le_mul_of_nonneg_left hq (show 0 ≤ q*u^4 by positivity)
  linarith only [hx,ha,hb,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ u^6 by positivity),
    sq_nonneg (q^3*u^3/12)]

theorem sixth_cancel (ht : 0 < t) :
    t - rebate t - (log (t/rebate t))^2 ≤ t^6/12 := by
  let u := middle t
  let q := 2*halfGap t/u^2
  have hb := rebate_pos ht
  have hc := rebate_le ht.le
  have hu : 0 < u := by unfold u middle; positivity
  have hg : 0 ≤ halfGap t := by unfold halfGap; linarith
  have h₀ : 0 ≤ q := by unfold q; positivity
  have h₁ : q ≤ 1 := (div_le_iff₀ (by positivity : 0 < u^2)).mpr
    (by rw [one_mul]; exact half_upper ht.le)
  have he : q*u^2 = 2*halfGap t := div_mul_cancel₀ _ (by positivity)
  have h₂ : 1-q ≤ u^2/6 := by
    apply le_of_mul_le_mul_right _ (show 0 < u^2 by positivity)
    have hl : u^2-u^4/6 ≤ 2*halfGap t := half_lower ht.le
    linarith only [hl,he]
  let r := t/rebate t-1
  have h₃ : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hb).mpr (by linarith))
  have hr : r/(2+r) = q*u/2 := by
    have hf : 2+r = (t+rebate t)/rebate t := by unfold r; field_simp; ring
    rw [hf,div_eq_mul_inv,inv_div]
    unfold r q u middle halfGap
    field_simp
  have hl : q*u+q^3*u^3/12 ≤ log (t/rebate t) := by
    have hh := ratio_log h₃
    rw [hr,show 1+r = t/rebate t by unfold r;ring] at hh
    linarith only [hh]
  have ha := algebraic_cancel hu.le h₀ h₁ h₂ hl
  rw [he,halfGap] at ha
  have hx : u ≤ t := by unfold u middle; linarith
  linarith only [ha,pow_le_pow_left₀ hu.le hx 6]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
