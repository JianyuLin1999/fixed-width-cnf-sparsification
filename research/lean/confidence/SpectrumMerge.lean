import SpectrumMass

/-!
# Combining two exponential contributions with a product error
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem merge_bonus (ht : 6 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ 6*x*y) :
    exp (-(t*x)) + exp (-(t*y)) ≤ 1 + exp (-(t*(x+y+z))) := by
  have ht' : 0 ≤ t := by linarith
  have h₁ : t*x ≤ exp (t*x)-1 := by linarith [add_one_le_exp (t*x)]
  have h₂ : t*y ≤ exp (t*y)-1 := by linarith [add_one_le_exp (t*y)]
  have h₃ : t*z ≤ t*x*(t*y) := by
    calc
      t*z ≤ t*(6*x*y) := mul_le_mul_of_nonneg_left hz ht'
      _ ≤ t*(t*x*y) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hx) hy) ht'
      _ = _ := by ring
  have h₄ := h₃.trans (mul_le_mul h₁ h₂ (by positivity) ((mul_nonneg ht' hx).trans h₁))
  apply le_of_mul_le_mul_right _ (exp_pos (t*(x+y)))
  rw [add_mul,add_mul,one_mul,←exp_add,←exp_add,←exp_add]
  rw [show -(t*x)+t*(x+y) = t*y by ring,show -(t*y)+t*(x+y) = t*x by ring,
    show -(t*(x+y+z))+t*(x+y) = -(t*z) by ring,
    show t*(x+y) = t*x+t*y by ring,exp_add]
  linarith only [h₄,add_one_le_exp (-(t*z))]

end
end Flagship.Containers.Routing.Precision.Spectrum
