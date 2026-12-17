import InsideAnchors

/-!
# Combining the two kinds of descriptors into a complete cover
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}
open Ranks (initial)

def localChosen (m q k : ℕ) (H : Graph n 2) := localList n m q k ∩ layer (m+1) H

theorem covers_all (hc : SplitFit m j t M H (initial n k)) (hq : 0 < q)
    (hj : q*m ≤ j) (hw : Width (m+1) t H)
    (hM : n.choose m * M + (localChosen m q k H).card ≤ Q) (hδ : 0 ≤ δ) :
    represents (dict n 2 (t.choose 2)) Q δ (solutions (edges n 2) H) := by
  obtain ⟨A,hA,hM₁,hS,h⟩ := hc
  let I := localChosen m q k H
  let f := fun X => reply (X,nexts H X) H
  let W := A ∪ I.image f
  have he : W.biUnion id = solutions (edges n 2) H := by
    unfold W
    rw [union_biUnion]
    apply Subset.antisymm
    · apply union_subset hS
      intro Y hy
      obtain ⟨U,hu,hy⟩ := mem_biUnion.mp hy
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
      exact Tables.sound (mem_filter.mp (mem_filter.mp (mem_inter.mp hx).2).1).2 Subset.rfl hy
    intro Y hy
    by_cases ht : (Y ∩ initial n k).card ≤ j
    · exact mem_union_left _ (h _ hy ht)
    obtain ⟨X,hx,hh⟩ := pigeonhole hq (hj.trans_lt (not_le.mp ht))
    have hp : X ∈ localList n m q k := mem_filter.mpr ⟨hx,hh.trans inter_subset_right⟩
    have hxy := hh.trans inter_subset_left
    have hi : X ∈ I := mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (edges_mono hxy).trans (mem_filter.mp hy).2⟩,mem_sets.mp (local_sets _ _ _ _ hp)⟩⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨f X,mem_image_of_mem _ hi,
      accepts hy (remainder hy (Or.inl hxy))⟩)
  refine ⟨W,union_subset hA ?_,(card_union_le _ _).trans
    ((Nat.add_le_add hM₁ card_image_le).trans hM),?_⟩
  · intro U hu
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
    exact Tables.one_mem _ _ _ (Nat.choose_le_choose _
      (hw _ (mem_filter.mp (mem_inter.mp hx).2).2))
  rw [he]
  simpa [distance] using (mul_nonneg hδ (Nat.cast_nonneg (solutions (edges n 2) H).card))

end
end Typical.Buckets
