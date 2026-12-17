import ShadowLaw

/-!
# Changing the source of one coordinate of each candidate
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

variable {P : Finset V}

def fits (P X R E : Finset V) :=
  ∀ w ∈ E, if w ∈ P then w ∈ X else w ∈ R

def test (A : Graph V) (L : Finset V → Finset V → Prop)
    (P X R : Finset V) :=
  ∃ E ∈ A, fits P X R E ∧ L E (X ∪ E)

theorem same_bit (he : v ∈ X ↔ v ∈ R) :
    test A L P X R ↔ test A L (insert v P) X R := by
  have h : ∀ E, fits P X R E ↔ fits (insert v P) X R E := by
    intro E
    apply forall_congr'
    intro w
    by_cases hw : w = v
    · subst w
      simp [he]
    · simp [hw]
  simp only [test,h]

theorem blue_to_red (hd : Down L) (h : test A L P (insert v X) R) (hy : v ∉ R) (hp : v ∉ P) :
    test A L (insert v P) (insert v X) R ∧ test A L (insert v P) X (insert v R) ∧
    test A L P X (insert v R) := by
  obtain ⟨E,hm,hf,hl⟩ := h
  have hv : v ∉ E := by
    intro h
    simpa [hp,hy] using hf v h
  have hh : fits P X R E := by
    intro w hw
    have h := show w ≠ v from fun he => hv (he ▸ hw)
    simpa [h] using hf w hw
  exact ⟨⟨E,hm,fun w hw => by
    have h : w ≠ v := fun he => hv (he ▸ hw)
    simpa [h] using hf w hw,hl⟩, by
      have hd : L E (X ∪ E) := by
        exact hd E (union_subset_union (subset_insert _ _) Subset.rfl) hl
      exact ⟨E,hm,fun w hw => by
        have h : w ≠ v := fun he => hv (he ▸ hw)
        simpa [h] using hh w hw,hd⟩,
     ⟨E,hm,fun w hw => by
        have h : w ≠ v := fun he => hv (he ▸ hw)
        simpa [h] using hh w hw,hd E (union_subset_union (subset_insert _ _) Subset.rfl) hl⟩⟩

end Shadow

end
end Flagship.Containers.Routing
