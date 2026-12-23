import KeepAugment

/-!
# Swapping a blocked point into a maximal legal set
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

def saturated (H : Graph V) (U Y : Finset V) :=
  Y ⊆ U ∧ Legal H Y ∧ ∀ v ∈ U, v ∉ Y → ¬Legal H (insert v Y)

theorem can_replace (hr : regular H W) (hw : U ⊆ W) (ht : saturated H U Y)
    (hj : Legal H J) (hs : J ⊆ U) (hv : v ∈ J) (hn : v ∉ Y) :
    ∃ u ∈ Y, u ∉ J ∧ Legal H ((insert v Y).erase u) := by
  have hy := ht.2.2 v (hs hv) hn
  have hc : v ∈ core H (insert v Y) := by
    rw [pivotal (mem_insert_self ..) hy,erase_insert hn]
    exact ht.2.1
  have hh : ¬core H (insert v Y) ⊆ J := fun h =>
    hr _ ((insert_subset (hs hv) ht.1).trans hw) ⟨⟨v,hc⟩,legal_sub hj h⟩
  obtain ⟨u,hu,hk⟩ := not_subset.mp hh
  have hx := core_sub _ _ hu
  exact ⟨u,(mem_insert.mp hx).resolve_left fun h => hk (h.symm ▸ hv),
    hk,(pivotal hx hy).mp hu⟩

theorem still_full (hr : regular H W) (hw : U ⊆ W) (ht : saturated H U Y)
    (hv : v ∈ U) (hn : v ∉ Y) (hu : u ∈ Y) (hl : Legal H ((insert v Y).erase u)) :
    saturated H U ((insert v Y).erase u) := by
  have hvu : v ≠ u := by rintro rfl;exact hn hu
  refine ⟨(erase_subset ..).trans (insert_subset hv ht.1),hl,?_⟩
  intro x hx hk hg
  have hxu : x ≠ u := by
    rintro rfl
    rw [insert_erase (mem_insert_of_mem hu)] at hg
    exact ht.2.2 v hv hn hg
  have hxv : x ≠ v := by rintro rfl;exact hk (mem_erase.mpr ⟨hvu,mem_insert_self ..⟩)
  have hxy : x ∉ Y := fun h => hk (mem_erase.mpr ⟨hxu,mem_insert_of_mem h⟩)
  have hf : fan H W Y {x,v} := by
    refine ⟨insert_subset (mem_filter.mpr ⟨hw hx,ht.2.2 x hx hxy⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw hv,ht.2.2 v hv hn⟩)),?_⟩
    simp [hxv]
  have hp : u ∈ pivots H Y {x,v} := by
    refine mem_filter.mpr ⟨hu,legal_sub hg ?_⟩
    intro a ha
    obtain ⟨ha,hb⟩ := mem_erase.mp ha
    by_cases h : a = x
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_erase.mpr ⟨ha,by
      simp only [mem_union,mem_insert,mem_singleton] at hb ⊢
      tauto⟩)
  exact hr _ (union_subset (ht.1.trans hw) (inside hf)) (of_fan ht.2.1 hf ⟨u,hp⟩)

end
end Flagship.Containers.Routing.Persistence
