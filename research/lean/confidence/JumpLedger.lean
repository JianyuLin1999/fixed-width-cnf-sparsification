import JumpValue

/-!
# A telescoping saving for the ordered purchase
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
/-- Cumulative quadratic error after j leaves in rank m+1. -/
def quad (m v j : ℝ) :=
  m*j+(1+v)*m*j*(j-1)-(2*j-1)*j*(j-1)/6

/-- Lower bound on the remaining saving, multiplied by m. -/
def gain (m v U A g j X : ℝ) :=
  (1-v)*(m-j)*X/2+2*m*v*(X-A)-m*U*X-(quad m v m-quad m v j)*A^2 + m*g/2

def step (m v U A j x : ℝ) :=
  ((m-j)*(1-v)+2*m*v-m*U)*x - (m*(j+1)+j*(m-j+2*m*v))*A^2

variable {m v j U A X g W : ℝ}

theorem gain_step (m v U A g j x X : ℝ) :
    step m v U A j x + gain m v U A g (j+1) (X-x) =
      gain m v U A g j X + (1-v)*((m+1-j)*x-X)/2 := by
  unfold gain step quad
  ring

theorem gain_base (hm : 0 ≤ m) (hv : 0 ≤ v) (hu : 0 ≤ U) (ha : X ≤ A)
    (hx : 0 ≤ X) :
    gain m v U A g m X ≤ m*g/2 := by
  unfold gain
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) hm) hv) (sub_nonpos.mpr ha),mul_nonneg (mul_nonneg hm hu) hx]

theorem step_lower (hm : 0 ≤ m) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hj : 0 ≤ j) (hj' : j ≤ m) (hu : 0 ≤ U) (hx : 0 ≤ x) (ha : x ≤ A)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hl : 1-j*A ≤ b)
    (hw : (m-j)*(1-v)+2*m*v-m*U-m*(j+1)*A ≤ W) :
    step m v U A j x ≤ W*b*x := by
  let B := (m-j)*(1-v)+2*m*v
  have hp : 0 ≤ B := add_nonneg (mul_nonneg (sub_nonneg.mpr hj')
    (sub_nonneg.mpr hv')) (by positivity)
  have hp' : B ≤ m-j+2*m*v := by unfold B; linarith [mul_nonneg (sub_nonneg.mpr hj') hv]
  have hA := hx.trans ha
  have h₁ := mul_le_mul_of_nonneg_right hw (mul_nonneg hb hx)
  have h₂ := mul_le_mul_of_nonneg_left hl (mul_nonneg hp hx)
  have h₃ := mul_le_mul_of_nonneg_left hb'
    (mul_nonneg (show 0 ≤ m*U+m*(j+1)*A by positivity) hx)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hj)
    (mul_nonneg hA hx)
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hA)
    (show 0 ≤ m*(j+1)+j*(m-j+2*m*v) by have hh := hp.trans hp'; positivity)
  unfold step
  unfold B at h₂ h₄
  linarith only [h₁,h₂,h₃,h₄,h₅]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
