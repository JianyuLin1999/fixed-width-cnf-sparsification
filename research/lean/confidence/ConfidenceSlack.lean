import ConfidenceSplit

/-!
# Stability in the scalar mixture inequality
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {ι : Type*} [DecidableEq ι] {e : V ↪ ι} {z₀ : ι → ℝ} {R : Graph ι}
variable {γ ρ θ ξ : ℝ}

theorem locate (ht : 0 ≤ t) (hs : 0 ≤ s) (ha : 0 ≤ a) (hg : 0 < γ) (hγ : γ ≤ 1)
    (hx : t*(1+γ) ≤ x*b^2) (hT : T ≤ s+a) (hy : t*T+δ < x)
    (hne : Real.exp (-(t*T+δ)) + Real.exp (-x) ≤
      Real.exp (-(t*s)) * Real.exp (-(x*min (b^2*a) 1)) +
      (1-Real.exp (-(t*s))) * Real.exp (-x)) :
    t*a ≤ δ/γ ∧ |t*(s-T)| ≤ δ/γ := by
  have hh : t*s + x*min (b^2*a) 1 ≤ t*T+δ := by
    have hh' : Real.exp (-(t*T+δ)) ≤ Real.exp (-(t*s)) * Real.exp (-(x*min (b^2*a) 1)) := by
      linarith [mul_nonneg (Real.exp_pos (-(t*s))).le (Real.exp_pos (-x)).le]
    rw [←Real.exp_add,Real.exp_le_exp] at hh'
    linarith
  have hl : b^2*a < 1 := by
    by_contra! h
    rw [min_eq_right h] at hh
    linarith [mul_nonneg ht hs]
  rw [min_eq_left hl.le] at hh
  have h₁ := mul_le_mul_of_nonneg_right hx ha
  have h₂ := mul_le_mul_of_nonneg_left hT ht
  have h₃ : t*a ≤ δ/γ := by
    rw [le_div_iff₀ hg]
    linarith
  have hp : 0 ≤ δ/γ := (mul_nonneg ht ha).trans h₃
  have hv : δ ≤ δ/γ := by
    simpa [hg.ne'] using mul_le_of_le_one_right hp hγ
  have hh₁ : 0 ≤ t*(1+γ)*a := by positivity
  exact ⟨h₃,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem control_error (h : |t*(s-T)| ≤ δ/γ)
    (h₀ : Real.exp (-(t*T+δ)) + Real.exp (-x) ≤ p) (h₁ : z ≤ Real.exp (-x)) :
    Real.exp (-(t*s)) - p + 2*z ≤
      Real.exp (-(t*T))*(Real.exp (δ/γ) - Real.exp (-δ)) + Real.exp (-x) := by
  have hu : Real.exp (-(t*s)) ≤ Real.exp (-(t*T)) * Real.exp (δ/γ) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith [(abs_le.mp h).1]
  rw [neg_add,Real.exp_add] at h₀
  linarith

end
end Flagship.Containers.Routing.Precision
