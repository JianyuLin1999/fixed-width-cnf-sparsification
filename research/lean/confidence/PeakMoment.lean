import PeakAvoid

/-!
# A scalar exponential moment for occupied coordinates
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

def hitRate (x : ℝ) := x/(1-Real.exp (-x))

theorem miss_low (hx : 0 < x) : 0 < 1-Real.exp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

theorem hit_nonneg (hx : 0 < x) : 0 ≤ hitRate x :=
  (div_pos hx (miss_low hx)).le

theorem hit_product (hx : 0 < x) :
    (1-Real.exp (-x))*hitRate x = x :=
  mul_div_cancel₀ _ (miss_low hx).ne'

theorem odds_rate (hx : 0 < x) : odds x * hitRate x = Real.exp x*x := by
  have he : odds x = Real.exp x*(1-Real.exp (-x)) := by
    rw [mul_sub,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one];rfl
  rw [he,mul_assoc,hit_product hx]

theorem scale_rate (hy : 0 < y) (hx : 0 < x) (hu : x ≤ 1) :
    hitRate (x*y) ≤ hitRate y := by
  have he : Real.exp (x * (-y) + (1-x) * 0) ≤ x*Real.exp (-y)+(1-x)*Real.exp 0 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hx.le (sub_nonneg.mpr hu)
      (by ring : x+(1-x)=1)
  rw [mul_zero,add_zero,mul_neg,Real.exp_zero] at he
  rw [hitRate,hitRate,div_le_div_iff₀ (miss_low (mul_pos hx hy)) (miss_low hy)]
  linarith [mul_le_mul_of_nonneg_left he hy.le]

theorem odds_tilt (hy : 0 < y) (ha : 0 ≤ a) :
    odds y * Real.exp (-a * hitRate y) ≤ odds (Real.exp (-a)*y) := by
  let f (u : ℝ) := odds (Real.exp (-u)*y) * Real.exp (u*hitRate y)
  let g (u : ℝ) := Real.exp (Real.exp (-u)*y) * (Real.exp (-u)*(-1)*y) *
    Real.exp (u*hitRate y) + odds (Real.exp (-u)*y) *
    (Real.exp (u*hitRate y)*(1*hitRate y))
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    exact ((((hasDerivAt_id' u).neg.exp.mul_const y).exp.sub_const 1).mul
      ((hasDerivAt_id' u).mul_const (hitRate y)).exp)
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici _)
    · exact fun u _ => (hd u).continuousAt.continuousWithinAt
    · exact fun u _ => (hd u).hasDerivWithinAt
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    have hx := mul_pos (Real.exp_pos (-u)) hy
    have hb := scale_rate hy (Real.exp_pos (-u)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu'))
    have hh : 0 < odds (Real.exp (-u)*y) := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    have he := mul_le_mul_of_nonneg_left hb hh.le
    rw [odds_rate hx] at he
    unfold g
    linarith [mul_le_mul_of_nonneg_right he (Real.exp_pos (u*hitRate y)).le]
  have hu := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  simp only [f,neg_zero,Real.exp_zero,one_mul,zero_mul,mul_one] at hu
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact hu

end
end Flagship.Containers.Routing.Precision
