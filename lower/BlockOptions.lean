import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

/-! Finite words read by a permutation assigning a rank to each coordinate. -/
namespace Phase3.BlockOptions

abbrev Word (t : ℕ) (A : Type*) := Fin t → A
abbrev Order (t : ℕ) := Equiv.Perm (Fin t)

noncomputable def options {t : ℕ} {A : Type*} [Fintype A]
    (S : Finset (Word t A)) (w : Word t A) (π : Order t) (i : Fin t) : Finset A := by
  classical
  exact Finset.univ.filter fun a => ∃ v ∈ S, v i = a ∧ ∀ j, π j < π i → v j = w j

noncomputable def denied {t : ℕ} {A : Type*} [Fintype A]
    (S : Finset (Word t A)) (w : Word t A) (i : Fin t) : Finset A := by
  classical
  exact Finset.univ.filter fun a => Function.update w i a ∉ S

def BlocksExtension {t : ℕ} {A : Type*} (S : Finset (Word t A)) (w : Word t A)
    (i : Fin t) (a : A) (T : Finset (Fin t)) : Prop :=
  i ∈ T ∧ ∀ v ∈ S, v i = a → ¬ (∀ j ∈ T, j ≠ i → v j = w j)

end Phase3.BlockOptions
