import JumpLedger

/-!
# Replacing the largest saving by the mean saving
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
variable {m v A X U g y : ℝ}

theorem quad_form (m v : ℝ) :
    quad m v m = m*((m+1)*(4*m-1)/6+v*m*(m-1)) := by
  unfold quad
  ring

theorem quad_bound (hm : 2 ≤ m) (hv : v ≤ 1/1000) :
    quad m v m ≤ m*(m+1)^2 := by
  rw [quad_form]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hh := mul_le_mul_of_nonneg_right hv (show 0 ≤ m*(m-1) by
    have h₁ : 0 ≤ m := by linarith
    have h₂ : 0 ≤ m-1 := by linarith
    positivity)
  nlinarith only [hm,hh,sq_nonneg m]

theorem replace_max (hm : 2 ≤ m) (hv : v ≤ 1/1000)
    (hy : 0 ≤ y) (ha : y ≤ A) (hs : (m+1)^2 * A ≤ 1/1000) (g U X : ℝ) :
    gain m v U y g 0 X ≤ gain m v U A g 0 X + (1-v)*((m+1)*A-(m+1)*y)/2 := by
  have h₁ : 0 < m := by linarith
  have h₂ : 0 ≤ A^2-y^2 := sub_nonneg.mpr (pow_le_pow_left₀ hy ha 2)
  have h₃ := mul_le_mul_of_nonneg_right (quad_bound hm hv) h₂
  have h₄ := mul_le_mul_of_nonneg_left (show A+y ≤ 2*A by linarith)
    (show 0 ≤ (m+1)^2 by positivity)
  have h₅ : 2*m*v+ m*(m+1)^2*(A+y) ≤ (1-v)*(m+1)/2 := by
    have h₆ := mul_le_mul_of_nonneg_left (show (m+1)^2*(A+y) ≤ 2/1000 by
      linarith only [hs,h₄]) h₁.le
    linarith only [hm,hv,h₆,mul_le_mul_of_nonneg_left hv h₁.le]
  have h₆ := mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr ha)
  unfold gain
  rw [show quad m v 0 = 0 by simp [quad]]
  linarith only [h₃,h₆]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
