import DegreeCells

/-!
# Recording a restricted input removes every edge inside the queried set
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}
variable {cost : Finset V → ℝ} {U Y : Finset V}

theorem counted (hs : Y ⊆ C) (hu : U ⊆ C) (h : Legal G (Y ∩ U)) :
    (induced G U).card + (induced G Y).card ≤ (induced G C).card := by
  have hd : Disjoint (induced G U) (induced G Y) := by
    refine disjoint_left.mpr fun E he he' => ?_
    obtain ⟨hE,hU⟩ := mem_filter.mp he
    exact h E hE (subset_inter (mem_filter.mp he').2 hU)
  rw [←card_union_of_disjoint hd]
  refine card_le_card (union_subset ?_ ?_)
  · exact fun E he => mem_filter.mpr
      ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans hu⟩
  · exact fun E he => mem_filter.mpr
      ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans hs⟩

def reveal (C U T : Finset V) := (C \ U) ∪ T

theorem recover (C U : Finset V) (h : T ⊆ U) : reveal C U T ∩ U = T := by
  apply Subset.antisymm
  · intro v hv
    obtain ⟨hv,hu⟩ := mem_inter.mp hv
    exact (mem_union.mp hv).resolve_left fun hm => (mem_sdiff.mp hm).2 hu
  exact subset_inter subset_union_right h

theorem reveal_cell (hs : S ⊆ U) (hu : U ⊆ C)
    (hp : ∀ I, P I → Legal G I)
    (hd : ∀ Y ⊆ C, (induced G U).card + (induced G Y).card ≤ (induced G C).card →
        (U.card:ℝ) - S.card < cost C - cost Y) :
    Partition P cost (fun _ Y => Y ⊂ C) S C := by
  refine ⟨fun I => I ∩ U,reveal C U,fun I hi hS hC => ?_⟩
  let Y := reveal C U (I ∩ U)
  have hY : Y ⊆ C := union_subset sdiff_subset (inter_subset_left.trans hC)
  have he : Y ∩ U = I ∩ U := recover C U inter_subset_right
  have hr : Legal G (Y ∩ U) := by rw [he];exact (hp _ hi).mono inter_subset_left
  have ht := hd Y hY (counted hY hu hr)
  have hn : (S.card:ℝ) ≤ U.card := by exact_mod_cast card_le_card hs
  have hj : ((I ∩ U).card:ℝ) ≤ U.card := by exact_mod_cast card_le_card inter_subset_right
  have hm : Y ⊂ C := by
    refine ⟨hY,fun hh => ?_⟩
    rw [Subset.antisymm hY hh] at ht
    linarith
  refine ⟨subset_inter hS hs,inter_subset_left,?_,hY,?_,?_,hm⟩
  · intro v hv
    by_cases h : v ∈ U
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hC hv,h⟩)
  · intro J _ hJ hY'
    exact Subset.antisymm ((inter_subset_inter hY' Subset.rfl).trans he.subset)
      (subset_inter hJ inter_subset_right)
  · change ((I ∩ U).card:ℝ) + cost Y ≤ _
    linarith

end
end Flagship.Containers.Routing.Degree
