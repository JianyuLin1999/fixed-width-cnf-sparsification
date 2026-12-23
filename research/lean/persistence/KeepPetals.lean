import KeepMatching

/-!
# Disjoint residual rows in a linear hypergraph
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

def linear (H : Graph V) :=
  ∀ E ∈ H, ∀ F ∈ H, E ≠ F → ∀ u ∈ E, u ∈ F → ∀ v ∈ E, v ∈ F → v = u

theorem core_inside (he : E ∈ H) (hs : E ⊆ Z) : core H Z ⊆ E :=
  fun _ h => (mem_filter.mp h).2.2 _ he hs

theorem petal_inside (he : E ∈ residual H Z) : E ⊆ spare H Z := by
  obtain ⟨F,hf,rfl⟩ := mem_image.mp he
  exact sdiff_subset_sdiff (mem_filter.mp hf).2 (Subset.refl _)

theorem separate (hl : linear H) (hc : (core H Z).Nonempty) :
    ∀ E ∈ residual H Z, ∀ F ∈ residual H Z, E ≠ F → Disjoint E F := by
  obtain ⟨u,hu⟩ := hc
  intro E he F hf hn
  obtain ⟨X,hx,rfl⟩ := mem_image.mp he
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hf
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  obtain ⟨hy,ht⟩ := mem_filter.mp hy
  refine disjoint_left.mpr fun v hv hw => ?_
  have he := hl _ hx _ hy (by rintro rfl;exact hn rfl)
    u (core_inside hx hs hu) (core_inside hy ht hu) v (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1
  exact (mem_sdiff.mp hv).2 (he.symm ▸ hu)

theorem one_core (hl : linear H) (hu : u ∈ core H Z) (he : E ∈ H) (hs : E ⊆ Z)
    (hv : v ∈ E \ core H Z) : core H Z = {u} := by
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  have hh : ¬∀ F ∈ H, F ⊆ Z → v ∈ F := fun h =>
    hn (mem_filter.mpr ⟨hs hv,(mem_filter.mp hu).2.1,h⟩)
  push Not at hh
  obtain ⟨F,hf,ht,hv'⟩ := hh
  have hne : E ≠ F := by rintro rfl;exact hv' hv
  exact Subset.antisymm (fun x hx => mem_singleton.mpr (hl _ he _ hf hne u
    (core_inside he hs hu) (core_inside hf ht hu)
    x (core_inside he hs hx) (core_inside hf ht hx))) (singleton_subset_iff.mpr hu)

end
end Flagship.Containers.Routing.Persistence
