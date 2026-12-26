import SplitFactor

/-!
# A linear bound propagated from the same price interval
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

def line (t : ℝ) := 1 + 2*t/3

theorem line_mono (h : t ≤ s) : line t ≤ line s := by unfold line; linarith

theorem line_one (ht : 0 ≤ t) : 1 ≤ line t := by unfold line; linarith

theorem same_interval (hx : 1 ≤ x) (h₀ : 0 ≤ t) (ht : t ≤ 1) :
    factor x * line (t+1-x) ≤ line t := by
  rcases le_total (3/2) x with ha|ha
  · rw [factor_high ha]
    unfold line
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ x-t-1/2)]
  rw [factor_low ha]
  unfold line
  rcases le_total (5/4) x with hb|hb
  · nlinarith [mul_nonneg (by linarith : 0 ≤ x-5/4) (sub_nonneg.mpr ht),
      mul_nonneg (by linarith : 0 ≤ 3/2-x) (by linarith : 0 ≤ 9/4-x)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 5/4-x) h₀,
      mul_nonneg (by linarith : 0 ≤ x-1/4) (sub_nonneg.mpr hx)]

theorem boundary (x : ℝ) :
    factor x * (line (2/5+2-x)/2) ≤ 1 := by
  rcases le_total (3/2) x with ha|ha
  · rw [factor_high ha]
    unfold line
    nlinarith [sq_nonneg (x-3/2)]
  rw [factor_low ha]
  unfold line
  nlinarith [sq_nonneg (x-3/2)]

theorem below_boundary (hx : 1 ≤ x) (ht : t ≤ 2/5) :
    factor x * (line (t+2-x)/2) ≤ 1 :=
  le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (line_mono (by linarith)) (by norm_num))
    (factor_pos hx)) (boundary x)

theorem previous_interval (hx : 1 ≤ x) (hu : x ≤ 3) (h₀ : 0 ≤ t) :
    factor x * (line (t+2-x)/2) ≤ line t := by
  rcases le_total t (2/5) with ht|ht
  · exact (below_boundary hx ht).trans (line_one h₀)
  have hc : factor x ≤ 2 := le_trans (min_le_left _ _) (by linarith : (1+x)/2 ≤ 2)
  have h := boundary x
  unfold line at *
  linarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ht)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
