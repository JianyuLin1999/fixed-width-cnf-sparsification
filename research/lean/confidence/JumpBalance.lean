import JumpAverage

/-!
# Absorbing the quadratic error without losing a linear term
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
variable {m v X U g y : ℝ}

theorem coarse (hm : 2 ≤ m) (hv : 0 ≤ v) (hv' : v ≤ 1/1000)
    (hu : U ≤ 1/1000) (hg : 0 ≤ g) (hy : 0 ≤ y)
    (hx : X = (m+1)*y) (hx' : X ≤ 1/1000)
    (hh : gain m v U y g 0 X ≤ m*v) : 49/100*X ≤ v := by
  have h₁ : 0 < m := by linarith
  have h₂ : 0 ≤ X := by rw [hx]; positivity
  have h₃ := mul_le_mul_of_nonneg_right (quad_bound hm hv') (sq_nonneg y)
  rw [show m*(m+1)^2 * y^2 = m*X^2 by rw [hx]; ring] at h₃
  have h₄ : 0 ≤ 3*X/2-2*y := by
    rw [hx]
    linarith only [hy,mul_le_mul_of_nonneg_right hm hy]
  have h₅ := mul_nonneg (mul_nonneg h₁.le hv) h₄
  unfold gain at hh
  rw [show quad m v 0 = 0 by simp [quad]] at hh
  apply le_of_mul_le_mul_left _ h₁
  linarith only [hh,h₃,h₅,mul_nonneg h₁.le hg,mul_nonneg h₁.le h₂,
    mul_le_mul_of_nonneg_left hu (mul_nonneg h₁.le h₂),
    mul_le_mul_of_nonneg_left hx' (mul_nonneg h₁.le h₂)]

theorem absorb_quad (hm : 2 ≤ m) (hv : v ≤ 1/1000) (hy : 0 ≤ y)
    (hx : X = (m+1)*y) (hl : 49/100*X ≤ v) :
    quad m v m * y^2 ≤ m*v*(3*X/2-2*y) := by
  have h₁ : 0 < m := by linarith
  have h₂ : 0 ≤ m-1 := by linarith
  have h₃ : (m+1)*(4*m-1)/6 + v*m*(m-1) ≤ (3*m-1)/2 * (49/100*(m+1)) := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right hv (show 0 ≤ m*(m-1) by positivity),
      mul_nonneg (show 0 ≤ m-2 by linarith) h₁.le]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ m*y^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hl (show 0 ≤ m*((3*m-1)/2)*y by
    have : 0 < 3*m-1 := by linarith
    positivity)
  rw [quad_form,hx]
  rw [hx] at h₅
  linarith only [h₄,h₅]

theorem balanced (hu₀ : 0 ≤ U) (hm : 2 ≤ m) (hv : 0 ≤ v) (hv' : v ≤ 1/1000)
    (hu : U ≤ 1/1000) (hg : 0 ≤ g) (hy : 0 ≤ y)
    (hx : X = (m+1)*y) (hx' : X ≤ 1/1000)
    (hh : gain m v U y g 0 X ≤ m*v) :
    X+g ≤ 2*v+6*v*U := by
  have h₁ : 0 < m := by linarith
  have hl := coarse hm hv hv' hu hg hy hx hx' hh
  have hs := absorb_quad hm hv' hy hx hl
  unfold gain at hh
  rw [show quad m v 0 = 0 by simp [quad]] at hh
  have hp : X+g ≤ 2*v+2*U*X := by
    apply le_of_mul_le_mul_left _ h₁
    linarith only [hs,hh]
  linarith only [hp,mul_le_mul_of_nonneg_left (show X ≤ 3*v by linarith) hu₀]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
