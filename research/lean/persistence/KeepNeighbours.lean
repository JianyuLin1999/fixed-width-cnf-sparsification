import KeepFine

/-!
# Neighbourhoods and the possible single replacements in a graph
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

def neighbours (H : Graph V) (W : Finset V) (u : V) :=
  W.filter fun v => ({v,u} : Finset V) ∈ H

omit [DecidableEq V] in
theorem lone (hr : ∀ E ∈ H, E.card = 2) (v : V) : Legal H {v} := by
  intro E he hs
  have h := card_le_card hs
  rw [hr E he,card_singleton] at h
  omega

theorem adjacent (hr : ∀ E ∈ H, E.card = 2) (hy : Legal H Y) (hu : u ∈ Y) :
    available H W Y u ⊆ neighbours H W u := by
  intro v hv
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  obtain ⟨hv,hn⟩ := mem_filter.mp hv
  have hne : v ≠ u := by
    rintro rfl
    exact hn (by rwa [insert_eq_of_mem hu])
  unfold Legal at hn
  push Not at hn
  obtain ⟨E,he,hs⟩ := hn
  have hv' : v ∈ E := by
    by_contra hh
    exact hy _ he fun _ hx => (mem_insert.mp (hs hx)).resolve_left fun h => hh (h ▸ hx)
  have hu' : u ∈ E := by
    by_contra hh
    apply ha _ he
    intro i hi
    refine mem_erase.mpr ⟨fun h => hh (h ▸ hi),?_⟩
    rcases mem_insert.mp (hs hi) with rfl|h
    · exact mem_union_right _ (mem_singleton_self _)
    exact mem_union_left _ h
  have heq : ({v,u} : Finset V) = E :=
    eq_of_subset_of_card_le (insert_subset hv' (singleton_subset_iff.mpr hu')) (by simp [hr E he,hne])
  exact mem_filter.mpr ⟨hv,by rwa [heq]⟩

theorem at_vertex (hr : ∀ E ∈ H, E.card = 2) (W : Finset V) (u : V) :
    available H W {u} u = neighbours H W u := by
  refine Subset.antisymm (adjacent hr (lone hr u) (mem_singleton_self _)) ?_
  intro v hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,fun h => h _ he (Subset.refl _)⟩,?_⟩
  apply legal_sub (lone hr v)
  exact fun _ hx => (mem_union.mp (mem_erase.mp hx).2).resolve_left fun h =>
    (mem_erase.mp hx).1 (mem_singleton.mp h)

end
end Flagship.Containers.Routing.Persistence
