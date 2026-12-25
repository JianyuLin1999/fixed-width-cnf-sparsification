import SpectrumExtend

/-!
# Uniform exponential convergence on any closed interval of constant index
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

theorem uniform (hr : 1 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (he : index r a = index r b) :
    ∃ C η L : ℝ, 0 < C ∧ 0 < η ∧ 0 < L ∧
      ∀ x, a ≤ x → x ≤ b → ∀ t ≥ L, ∀ strict : Bool,
        |exp (t*x) * worst r x t strict - index r a| ≤ C * exp (-(t*η)) := by
  obtain ⟨C,η,L,hC,hη,hL,h₁⟩ := exponential hr ha
  obtain ⟨D,ε,M,hD,hε,hM,h₂⟩ := exponential hr (ha.trans hab)
  refine ⟨C+D,min η ε,max L M,by positivity,by positivity,by positivity,?_⟩
  intro x hx hx' t ht strict
  obtain ⟨htL,htM⟩ := max_le_iff.mp ht
  have ht' := hL.trans_le htL
  have hl := normalized_mono hr ha ht' hx strict
  have hu := normalized_mono hr (ha.trans hx) ht' hx' strict
  have h₃ := (abs_le.mp (h₁ t htL strict)).1
  have h₄ := (abs_le.mp (h₂ t htM strict)).2
  rw [←he] at h₄
  have h₅ : C * exp (-(t*η)) ≤ (C+D) * exp (-(t*min η ε)) :=
    mul_le_mul (le_add_of_nonneg_right hD.le)
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) ht'.le)))
      (exp_pos _).le (by positivity)
  have h₆ : D * exp (-(t*ε)) ≤ (C+D) * exp (-(t*min η ε)) :=
    mul_le_mul (le_add_of_nonneg_left hC.le)
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _) ht'.le)))
      (exp_pos _).le (by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem lower_window (hr : 1 ≤ r) (hT : 0 < T) (ht : 0 < t)
    (hx : x ≤ T) (strict : Bool) :
    exp (-(t*(T-x))) * (index r T - (index r T:ℝ)^2 * exp (-(t/4))) ≤
      exp (t*x) * worst r x t strict := by
  have h₁ := feasible_lower ht hT strict (realize hr hT.le)
  have h₂ := increase hr ht hT hx strict
  have hu : (index r T:ℝ) - (index r T:ℝ)^2 * exp (-(t/4)) ≤
      exp (t*T) * worst r x t strict :=
    (sub_le_iff_le_add.mpr h₁).trans (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq ?_
  rw [←mul_assoc,←exp_add,show -(t*(T-x))+t*T = t*x by ring]

end
end Flagship.Containers.Routing.Precision.Spectrum
