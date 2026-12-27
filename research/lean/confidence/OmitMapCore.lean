import OmitAnchor

/-!
# Exchanging vertices of a fixed optimal cover

If S is an independent subset of C, its neighbors outside C are
precisely the vertices that must be added when S is removed.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {W C D S : Finset V} {H : Graph V} {w : V → ℝ} {T : ℝ}

def anchorNbr (H : Graph V) (W C S : Finset V) :=
  S.biUnion (adj H (W \ C))

theorem anchorNbr_sub (H : Graph V) (W C S : Finset V) :
    anchorNbr H W C S ⊆ W \ C :=
  biUnion_subset.mpr fun u _ => adj_sub H _ u

theorem anchor_cover (hr : ranked H W 2) (hf : Loopless H)
    (ho : Hits (singles C) H) (hl : Legal H S) :
    Hits (singles ((C \ S) ∪ anchorNbr H W C S)) H := by
  apply touches.mpr
  intro E he
  obtain ⟨u,hu,hc⟩ := touches.mp ho E he
  by_cases hs : u ∈ S
  · obtain ⟨v,hv,rfl⟩ := pair_of_mem hr hf he hu
    have hn : v ∉ S := fun h => hl _ he (insert_subset hs (singleton_subset_iff.mpr h))
    refine ⟨v,by simp,?_⟩
    by_cases h : v ∈ C
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hn⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hs,adj_mem.mpr
      ⟨mem_sdiff.mpr ⟨(adj_mem.mp hv).1,h⟩,he⟩⟩)
  exact ⟨u,hu,mem_union_left _ (mem_sdiff.mpr ⟨hc,hs⟩)⟩

theorem anchor_restore (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hf : Loopless H)
    (ht : Costly H w T) (hc : Pure H W w T C) (hd : Pure H W w T D) :
    (C \ (C \ D)) ∪ anchorNbr H W C (C \ D) = D := by
  let S := C \ D
  let B := (C \ S) ∪ anchorNbr H W C S
  have hs : Legal H S := cover_legal hd.2.2 disjoint_sdiff_self_right
  have hb : B ⊆ D := by
    refine union_subset ?_ (biUnion_subset.mpr ?_)
    · intro u hu
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
      by_contra h
      exact hn (mem_sdiff.mpr ⟨hu,h⟩)
    intro u hu v hv
    obtain ⟨x,hx,hD⟩ := touches.mp hd.2.2 _ (adj_mem.mp hv).2
    rcases mem_insert.mp hx with rfl|h
    · exact False.elim ((mem_sdiff.mp hu).2 hD)
    exact (mem_singleton.mp h) ▸ hD
  have he := ht _ (anchor_cover hr hf hc.2.2 hs)
  rw [sites_price] at he
  change T ≤ ∑ u ∈ B, w u at he
  change B = D
  apply Subset.antisymm hb
  by_contra hn
  have hp : 0 < ∑ u ∈ D \ B, w u :=
    sum_pos (fun u _ => hw u) (sdiff_nonempty.mpr hn)
  rw [sum_sdiff_eq_sub hb,hd.2.1] at hp
  exact hp.not_ge (sub_nonpos.mpr he)

theorem anchor_difference (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hf : Loopless H)
    (ht : Costly H w T) (hc : Pure H W w T C) (hd : Pure H W w T D) :
    D \ C = anchorNbr H W C (C \ D) := by
  have he := anchor_restore hw hr hf ht hc hd
  ext u
  have hn : u ∈ anchorNbr H W C (C \ D) → u ∉ C :=
    fun h => (mem_sdiff.mp (anchorNbr_sub _ _ _ _ h)).2
  have hh : u ∈ D ↔ u ∈ C \ (C \ D) ∪ anchorNbr H W C (C \ D) := by rw [he]
  rw [mem_sdiff,hh,mem_union]
  simp only [mem_sdiff]
  tauto

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
