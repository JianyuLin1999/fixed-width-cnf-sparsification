import SoftPatch

/-!
# Combining copies and adjoining the distinguished edge
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

theorem merge {J : Type} {I : Finset J} {K : J → Graph V}
    (ht : ∀ i ∈ I, Twin (K i))
    (hh : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ E ∈ K i, ∀ F ∈ K j, (E ∩ F).card ≤ 1) :
    Twin (I.biUnion K) := by
  constructor
  · intro E he
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    exact (ht i hi).size _ h
  · intro E he F hf hn
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    obtain ⟨j,hj,h'⟩ := mem_biUnion.mp hf
    by_cases he : i = j
    · subst j; exact (ht i hi).two _ h _ h' hn
    exact (hh _ hi _ hj he _ h _ h').trans (by decide)
  · intro E he F hf S hs h₁ h₂ h₃ h₄
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    obtain ⟨j,hj,h'⟩ := mem_biUnion.mp hf
    obtain ⟨l,hl,h''⟩ := mem_biUnion.mp hs
    have hij : i = j := by
      by_contra hn
      have := hh _ hi _ hj hn _ h _ h'
      omega
    have hil : i = l := by
      by_contra hn
      have := (card_le_card (subset_inter inter_subset_left h₄)).trans (hh _ hi _ hl hn _ h _ h'')
      omega
    subst j l
    exact (ht i hi).unique _ h _ h' _ h'' h₁ h₂ h₃ h₄

theorem shared (hh : ∀ E ∈ H, (R ∩ E).card = 2)
    (hi : Set.InjOn (fun E => R ∩ E) H)
    (he : E ∈ H) (hf : F ∈ H) (hp : 2 ≤ P.card)
    (h₁ : P ⊆ R) (h₂ : P ⊆ E) (h₃ : P ⊆ F) : E = F := by
  apply hi he hf
  exact (eq_of_subset_of_card_le (subset_inter h₁ h₂) ((hh _ he).le.trans hp)).symm.trans
    (eq_of_subset_of_card_le (subset_inter h₁ h₃) ((hh _ hf).le.trans hp))

theorem attach (ht : Twin H) (hr : 9 ≤ R.card)
    (hh : ∀ E ∈ H, (R ∩ E).card = 2) (hi : Set.InjOn (fun E => R ∩ E) H) :
    Twin (insert R H) := by
  constructor
  · intro E he
    rcases mem_insert.mp he with rfl|h
    · exact hr
    exact ht.size _ h
  · intro E he F hf hn
    rcases mem_insert.mp he with rfl|h <;> rcases mem_insert.mp hf with rfl|h'
    · exact (hn rfl).elim
    · exact (hh _ h').le
    · rw [inter_comm]; exact (hh _ h).le
    exact ht.two _ h _ h' hn
  · intro E he F hf S hs h₁ h₂ h₃ h₄
    rcases mem_insert.mp he with e|h
    · subst E
      exact shared hh hi ((mem_insert.mp hf).resolve_left (Ne.symm h₁))
        ((mem_insert.mp hs).resolve_left (Ne.symm h₂)) h₃ inter_subset_left inter_subset_right h₄
    rcases mem_insert.mp hf with f|h'
    · subst F
      rcases mem_insert.mp hs with rfl|h''
      · rfl
      exact (h₂ (shared hh hi h h'' h₃ inter_subset_right inter_subset_left h₄)).elim
    rcases mem_insert.mp hs with s|h''
    · subst S
      exact (h₁ (shared hh hi h h' h₃ h₄ inter_subset_left inter_subset_right)).elim
    exact ht.unique _ h _ h' _ h'' h₁ h₂ h₃ h₄

end
end Flagship.Containers.Routing.Soft.Families
