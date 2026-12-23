import KeepNeighbours

/-!
# In a graph only interactions inside the proposed set remain
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem replace_graph (hr : ∀ E ∈ H, E.card = 2) (hy : Legal H Y) (hu : u ∈ Y)
    (hs : R ⊆ available H W Y u) : allows H Y u R ↔ Legal H R := by
  constructor
  · intro h
    apply legal_sub h
    intro v hv
    have hh := (mem_filter.mp (mem_filter.mp (hs hv)).1).2
    refine mem_erase.mpr ⟨?_,mem_union_right _ hv⟩
    rintro rfl
    exact hh (by rwa [insert_eq_of_mem hu])
  intro h E he ht
  have hn : ¬E ⊆ R := h E he
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  have hY := (mem_union.mp (mem_erase.mp (ht hv)).2).resolve_right hv'
  obtain ⟨i,hi,hne⟩ := exists_mem_ne (show 1 < E.card by rw [hr E he]; decide) v
  have heq : ({i,v} : Finset V) = E :=
    eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hv)) (by simp [hr E he,hne])
  have hi' : i ∈ R := (mem_union.mp (mem_erase.mp (ht hi)).2).resolve_left fun hi' =>
    hy _ he (heq ▸ insert_subset hi' (singleton_subset_iff.mpr hY))
  apply (mem_filter.mp (hs hi')).2 _ he
  rw [←heq]
  exact insert_subset (mem_erase.mpr ⟨(mem_erase.mp (ht hi)).1,
    mem_union_right _ (mem_singleton_self _)⟩) (singleton_subset_iff.mpr
      (mem_erase.mpr ⟨(mem_erase.mp (ht hv)).1,mem_union_left _ hY⟩))

def neighbourhoods (H : Graph V) (W : Finset V) :=
  ∀ u ∈ W, (∃ P ∈ (neighbours H W u).powersetCard 2, Legal H P) → Legal H (neighbours H W u)

end
end Flagship.Containers.Routing.Persistence
