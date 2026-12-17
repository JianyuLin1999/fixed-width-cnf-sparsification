import MinEdges

/-!
# Unions of generators and inclusion-minimal nonempty remainders
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


/-- The union closure, including the empty union. -/
def hull (H : Graph V) : Graph V :=
  ((H.biUnion id).powerset).filter fun X => ∀ v ∈ X, ∃ E ∈ H, v ∈ E ∧ E ⊆ X

theorem in_hull : X ∈ hull H ↔ ∀ v ∈ X, ∃ E ∈ H, v ∈ E ∧ E ⊆ X := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
  intro v hv
  obtain ⟨E, he, hve, -⟩ := h v hv
  exact mem_biUnion.mpr ⟨E, he, hve⟩

@[simp] theorem empty_in (H : Graph V) : ∅ ∈ hull H := by simp [in_hull]

theorem union_in (hx : X ∈ hull H) (he : E ∈ H) : X ∪ E ∈ hull H := by
  apply in_hull.mpr
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨D, hd, hvd, hdx⟩ := in_hull.mp hx v hv
    exact ⟨D, hd, hvd, hdx.trans subset_union_left⟩
  · exact ⟨E, he, hv, subset_union_right⟩

def tails (H : Graph V) (X : Finset V) : Graph V :=
  (H.image fun E => E \ X).filter Finset.Nonempty

theorem is_tail : F ∈ tails H X ↔ (∃ E ∈ H, E \ X = F) ∧ F.Nonempty :=
  mem_filter.trans (and_congr_left' mem_image)

def live (H : Graph V) (X : Finset V) : Graph V := trim (tails H X)
def big (H : Graph V) (r : ℕ) (X : Finset V) : Graph V :=
  (live H X).filter fun F => r / 2 < F.card
def small (H : Graph V) (r : ℕ) (X : Finset V) : Graph V :=
  (live H X).filter fun F => F.card ≤ r / 2

theorem big_live (hf : F ∈ big H r X) : F ∈ live H X := (mem_filter.mp hf).1
theorem lives (hf : F ∈ live H X) : (∃ E ∈ H, E \ X = F) ∧ F.Nonempty :=
  is_tail.mp (trim_subset _ hf)
theorem apart (hf : F ∈ live H X) : Disjoint X F := by
  obtain ⟨E,-,rfl⟩ := (lives hf).1
  exact disjoint_sdiff_self_right

theorem add_live (hx : X ∈ hull H) (hf : F ∈ live H X) : X ∪ F ∈ hull H := by
  obtain ⟨E,he,rfl⟩ := (lives hf).1
  rw [union_sdiff_self_eq_union]
  exact union_in hx he

theorem merge_live (hx : X ∈ hull H) (hy : Y ∈ hull (small H r X)) :
    Disjoint X Y ∧ X ∪ Y ∈ hull H := by
  refine ⟨disjoint_left.mpr ?_, in_hull.mpr ?_⟩
  · intro v hv hw
    obtain ⟨F,hf,hvF,-⟩ := in_hull.mp hy v hw
    exact disjoint_left.mp (apart (mem_filter.mp hf).1) hv hvF
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨E,he,hvE,hex⟩ := in_hull.mp hx v hv
    exact ⟨E,he,hvE,hex.trans subset_union_left⟩
  obtain ⟨F,hf,hvF,hfy⟩ := in_hull.mp hy v hv
  obtain ⟨E,he,hvE,hEF⟩ := in_hull.mp (add_live hx (mem_filter.mp hf).1) v
    (mem_union_right _ hvF)
  exact ⟨E,he,hvE,hEF.trans (union_subset_union (Subset.refl _) hfy)⟩

end
end Flagship.Containers.Fragments
