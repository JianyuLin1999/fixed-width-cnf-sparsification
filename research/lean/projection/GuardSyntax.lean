import ClauseStability

/-!
# Eliminating every literal copy of a positive hyperedge
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


def inputs (H : Finset (Finset V)) := H.image (copyClause id)
def independent (H : Finset (Finset V)) := univ.filter fun Z => ∀ E ∈ H, ¬E ⊆ Z

def Exact (H : Finset (Finset V)) (F : CNF V) :=
  models F = independent H ∧ Disjoint F (inputs H)

def Anchored (H A : Finset (Finset V)) (f : Finset V → V) : Prop :=
  A ⊆ H ∧ (∀ E ∈ H, f E ∉ E) ∧
    ∀ Z, (∀ E ∈ H, E ⊆ Z → f E ∈ Z) → (∀ E ∈ A, ¬ E ⊆ Z) → ∀ E ∈ H, ¬ E ⊆ Z

def fails (C : Clause V) (Z : Finset V) := ∀ m ∈ C, bits Z m.1 ≠ m.2

@[simp] theorem mem_independent : Z ∈ independent H ↔ ∀ E ∈ H, ¬ E ⊆ Z := by
  simp [independent]

theorem has_failure : Z ∉ models F ↔ ∃ C ∈ F, fails C Z := by
  simp only [mem_models,Sat,fails]
  push Not
  rfl

theorem avoids (h : Z ∈ models F) (hh : C ∈ F) (hf : fails C Z) : False :=
  (has_failure.mpr ⟨C,hh,hf⟩) h

omit [Fintype V] in
theorem supported (h : fails C Z) : support C ⊆ Z := by
  intro v hv
  simpa [bits] using h (v,true) (in_support.mp hv)

omit [Fintype V] in
theorem fails.trim (h : fails C Z) : fails C (support C) := by
  rintro ⟨v,b⟩ hv
  cases b
  · have hv' : v ∉ Z := by simpa [bits] using h (v,false) hv
    have hn : v ∉ support C := fun he => hv' (supported h he)
    simp [bits,hn]
  · simp [bits, in_support.mpr hv]

theorem covers_edge (he : models F = independent H) (h : C ∈ F) (hf : fails C Z) :
    ∃ E ∈ H, E ⊆ support C := by
  by_contra! hx
  exact avoids (show support C ∈ models F by rwa [he,mem_independent]) h hf.trim

omit [Fintype V] in
theorem positive_only (h : ∀ v, (v,false) ∉ C) :
    copyClause id (support C) = C := by
  ext ⟨v,b⟩
  cases b <;> simp [copyClause,in_support,h]

theorem clause_for (hu : ∀ E ∈ H, E.card = k) (h : Exact H F) (hm : E ∈ H) :
    ∃ C ∈ F, support C = E ∧ ∃ v, v ∉ E ∧ (v,false) ∈ C := by
  have hn : E ∉ models F := by
    rw [h.1,mem_independent]
    exact fun hh => hh E hm Subset.rfl
  obtain ⟨C,hC,hf⟩ := has_failure.mp hn
  obtain ⟨U,hU,hs⟩ := covers_edge h.1 hC hf
  have h₀ : support C = E :=
    eq_of_subset_of_card_le (supported hf) (by rw [hu E hm,← hu U hU]; exact card_le_card hs)
  refine ⟨C,hC,h₀,?_⟩
  have h₁ : ∃ v, (v,false) ∈ C := by
    by_contra! he
    apply disjoint_left.mp h.2 hC
    rw [← positive_only he,h₀]
    exact mem_image_of_mem _ hm
  obtain ⟨v,hv⟩ := h₁
  exact ⟨v,by simpa [bits] using hf (v,false) hv,hv⟩

end
end Robust.Guards
