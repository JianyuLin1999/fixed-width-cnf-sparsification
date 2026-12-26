import SplitBoundary

/-!
# Two affine estimates for a nonintegral allowance
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def curve (t : ℝ) := max (1+t/2) (15/16+5*t/8)

theorem curve_floor (t : ℝ) : 1+t/2 ≤ curve t := le_max_left _ _

theorem curve_one (ht : 0 ≤ t) : 1 ≤ curve t := by linarith [curve_floor t]

theorem curve_high (ht : 1/2 ≤ t) : curve t = 15/16+5*t/8 :=
  max_eq_right (by linarith)

theorem curve_low (ht : t ≤ 1/2) : curve t = 1+t/2 :=
  max_eq_left (by linarith)

theorem curve_top (ht : t ≤ 1) : curve t ≤ 25/16 :=
  max_le (by linarith) (by linarith)

theorem curve_same (hx : 1 ≤ x) (hs : x ≤ t+1) (ht : t ≤ 1) :
    factor x * curve (t+1-x) ≤ curve t := by
  rcases le_total (3/2) x with ha|ha
  · rw [factor_high ha,curve_low (by linarith),curve_high (by linarith)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ x-3/2) (by linarith : 0 ≤ x-t-1/2)]
  rw [factor_low ha]
  rcases le_total (t+1-x) (1/2) with hb|hb
  · rw [curve_low hb]
    rcases le_total t (1/2) with hc|hc
    · rw [curve_low hc]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 3/2-x) (by linarith : 0 ≤ t+1-x)]
    rw [curve_high hc]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3/2-x) (by linarith : 0 ≤ t+1-x)]
  rw [curve_high hb,curve_high (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 3/2-x) (by linarith : 0 ≤ t+1-x-1/2)]

theorem curve_edge (y : ℝ) : (7/2-y)*curve y ≤ 4 := by
  rcases le_total (1/2) y with ha|ha
  · rw [curve_high ha]
    nlinarith [sq_nonneg (1-y)]
  rw [curve_low ha]
  nlinarith [sq_nonneg (y-3/4)]

theorem curve_across (hx : t+1 ≤ x) (hu : x ≤ t+2) :
    factor x * (curve (t+2-x)/2) ≤ 1 ∨
    1/2 < t ∧ factor x * (curve (t+2-x)/2) ≤ curve t := by
  have ha : 1 ≤ curve (t+2-x) := curve_one (by linarith)
  have hb := curve_edge (t+2-x)
  have hf := mul_le_mul_of_nonneg_right
    (show factor x ≤ (1+x)/2 from min_le_left _ _) (by linarith : 0 ≤ curve (t+2-x))
  rcases le_or_gt t (1/2) with ht|ht
  · left
    linarith [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ curve (t+2-x))]
  right
  refine ⟨ht,?_⟩
  linarith [curve_floor t,mul_le_mul_of_nonneg_left
    (curve_top (show t+2-x ≤ 1 by linarith)) (by linarith : 0 ≤ t-1/2)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
