import KeepGraph

/-!
# The blocked vertices and exchanges in a star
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

def spokes (u : V) (S : Finset V) := S.image fun v => ({v,u} : Finset V)

theorem spokes_rank (hu : u ∉ S) :
    Based (spokes u S) (insert u S) ∧ ∀ E ∈ spokes u S, E.card = 2 := by
  constructor
  · intro E he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact ⟨insert_nonempty ..,insert_subset (mem_insert_of_mem hv)
      (singleton_subset_iff.mpr (mem_insert_self ..))⟩
  intro E he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  have hn : v ≠ u := fun h => hu (h ▸ hv)
  simp [hn]

theorem without_hub (S : Finset V) (hy : u ∉ Y) : Legal (spokes u S) Y := by
  intro E he ht
  obtain ⟨v,_,rfl⟩ := mem_image.mp he
  exact hy (ht (mem_insert_of_mem (mem_singleton_self u)))

theorem only_hub (hs : Y ⊆ insert u S) (hy : Legal (spokes u S) Y)
    (hf : fan (spokes u S) (insert u S) Y R) : Y = {u} := by
  have hu : u ∈ Y := by
    by_contra hn
    obtain ⟨v,hv,h⟩ := exists_mem_ne (show 1 < R.card from hf.2) u
    exact (mem_filter.mp (hf.1 hv)).2 (without_hub _ (by simp [h.symm,hn]))
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hu)
  intro v hv
  rcases mem_insert.mp (hs hv) with rfl|ht
  · exact mem_singleton_self _
  exact False.elim (hy _ (mem_image_of_mem (fun i => ({i,u} : Finset V)) ht)
    (insert_subset hv (singleton_subset_iff.mpr hu)))

theorem hub_blocked (hu : u ∉ S) : blocked (spokes u S) (insert u S) {u} = S := by
  ext v
  refine ⟨fun h => ?_,fun h => mem_filter.mpr ⟨mem_insert_of_mem h,fun hl =>
    hl _ (mem_image_of_mem (fun i => ({i,u} : Finset V)) h) (Subset.refl _)⟩⟩
  obtain ⟨h,hb⟩ := mem_filter.mp h
  exact (mem_insert.mp h).resolve_left fun he =>
    hb (by rw [he,insert_eq_of_mem (mem_singleton_self _)]; exact lone (spokes_rank hu).2 _)

end
end Flagship.Containers.Routing.Persistence
