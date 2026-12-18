import OverlapBlocks

/-!
# Representing block assignments by partial words
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

theorem encode (h : A ∈ sol (blocks t b)) : ∃ w, A = read (t:=t) (b:=b) w := by
  have h₀ (u : Fin t) : ∃ o : Option (Fin b), ∀ a, A (pos u a) = false ↔ o = some a := by
    by_cases he : ∃ a, A (pos u a) = false
    · obtain ⟨d,hd⟩ := he
      refine ⟨some d,fun a => ?_⟩
      simp only [Option.some.injEq]
      exact ⟨fun ha => at_most.mp h u d a hd ha,fun he => he ▸ hd⟩
    push Not at he
    exact ⟨none,by simp [he]⟩
  choose w hw using h₀
  refine ⟨w,?_⟩
  funext j
  obtain ⟨u,a,rfl⟩ := positions j
  have hh := (hw u a).trans (zero_pos w).symm
  cases h₁ : A (pos u a) <;> cases h₂ : read w (pos u a) <;> simp_all only [Bool.true_eq_false,
    iff_false,iff_true,not_true_eq_false]

theorem sound_of_words (h : ∀ u a d, a ≠ d → ∀ A ∈ sol G,
    A (pos u a) = true ∨ A (pos u d) = true) :
    sol G ⊆ sol (blocks t b) := by
  intro A ha
  apply at_most.mpr
  intro u a d h₁ h₂
  by_contra hn
  have hx := h u a d hn A ha
  simp [h₁,h₂] at hx

end
end Flagship.Binary.Multiplicity
