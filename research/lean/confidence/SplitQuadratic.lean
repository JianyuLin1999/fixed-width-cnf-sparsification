import SplitRadix

/-!
# A cubic certificate for the conditional incidence bound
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

def testPoly (x b : ℝ) : ℝ :=
  radix*(1+29/50)*b^2-x*(1+radix+29/50*x)*b+x^2

theorem test_positive (hx : 1 ≤ x) (hu : x ≤ 89/50) :
    0 ≤ testPoly x (7*x/5-89/125) := by
  have h₁ := mul_nonneg (sq_nonneg (x-1)) (sub_nonneg.mpr hu)
  have h₂ := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)
  unfold testPoly radix
  linarith only [h₁,h₂,hx,hu]

theorem test_increasing (hx : 1 ≤ x) (hu : x ≤ 89/50)
    (hb : 7*x/5-89/125 < b) : 0 < testPoly x b := by
  apply lt_of_le_of_lt (test_positive hx hu)
  have ha : 0 < radix*(1+29/50)*(b+(7*x/5-89/125))-x*(1+radix+29/50*x) := by
    unfold radix
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]
  unfold testPoly
  linarith only [mul_pos (sub_pos.mpr hb) ha]

theorem test_nonpos (hb : 0 ≤ b)
    (h₁ : 1 ≤ radix*b) (h₂ : b*(1+29/50*z) ≤ 1)
    (h₃ : b*radix*(1-z) ≤ x-z) : testPoly x (x*b) ≤ 0 := by
  have hr : radix*b-x ≤ (radix*b-1)*z := by linarith
  have he := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 29/50*b)
  have hf := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)
  have hm : radix*(1+29/50)*b^2-(1+radix+29/50*x)*b+1 ≤ 0 := by linarith
  unfold testPoly
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hm]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
