import NecessaryScale

/-!
# Keeping the whole complement and sampling only one portion of each neighborhood
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}


theorem fit_anchor (hc : Extendible (m+B.card) H) (hy : Y ∈ solutions (edges n 2) H) :
    ∃ X ∈ layer m H, Disjoint X B ∧ Y \ X ⊆ nexts H X := by
  obtain ⟨U,hu,hc',hy'⟩ :
      ∃ U ∈ solutions (edges n 2) H, m+B.card ≤ U.card ∧ Y ⊆ U := by
    rcases le_total Y.card (m+B.card) with h|h
    · obtain ⟨U,hU,h⟩ := complete hc hy h
      exact ⟨U,(mem_filter.mp hU).1,(mem_filter.mp hU).2.ge,h⟩
    exact ⟨Y,hy,h,Subset.rfl⟩
  have hv : m ≤ (U \ B).card :=
    (Nat.le_sub_of_add_le hc').trans (le_card_sdiff _ _)
  obtain ⟨X,hx⟩ := powersetCard_nonempty.mpr hv
  obtain ⟨hs,hx'⟩ := mem_powersetCard.mp hx
  have hs' : X ⊆ U := hs.trans sdiff_subset
  refine ⟨X,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(edges_mono hs').trans
    (mem_filter.mp hu).2⟩,hx'⟩,disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hs hx)).2),?_⟩
  exact (sdiff_subset_sdiff hy' Subset.rfl).trans (remainder hu (Or.inl hs'))

def SplitFit (m j t M : ℕ) (H : Graph n 2) (P : Point n) :=
  ∃ A ⊆ dict n 2 (t.choose 2), A.card ≤ n.choose m * M ∧
    A.biUnion id ⊆ solutions (edges n 2) H ∧
      ∀ Y ∈ solutions (edges n 2) H, (Y ∩ P).card ≤ j → Y ∈ A.biUnion id

theorem split_assemble (hc : Extendible (m+B.card) H) (hd : Designed p j t M)
    (hw : ∀ X ∈ layer m H, Disjoint X B →
      (P ∩ nexts H X).card ≤ p ∧ t + (nexts H X \ P).card ≤ s) :
    SplitFit m j s M H P := by
  let I := (layer m H).filter fun X => Disjoint X B
  have cov (X) (hx : X ∈ I) : Covers (P ∩ nexts H X) j t M :=
    restrict_design hd (hw X (mem_filter.mp hx).1 (mem_filter.mp hx).2).1
  unfold Covers at cov
  choose! F hF hs hY using cov
  let R := fun X a => reply (X,a ∪ (nexts H X \ P)) H
  let W := fun X => (F X).image (R X)
  refine ⟨I.biUnion W,?_,?_,?_,?_⟩
  · intro Z hz
    obtain ⟨X,hx,hz⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    apply Tables.one_mem
    apply Nat.choose_le_choose
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add_right (hs X hx a ha).2 _).trans
      (hw X (mem_filter.mp hx).1 (mem_filter.mp hx).2).2
  · have hn : I.card ≤ n.choose m := by
      rw [← card_masks]
      exact card_le_card fun _ hx => mem_masks.mpr (mem_filter.mp (mem_filter.mp hx).1).2
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun X (hx : X ∈ I) =>
      show (W X).card ≤ M from card_image_le.trans (hF X hx))).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn
  · intro Y hy
    obtain ⟨Z,hz,hy⟩ := mem_biUnion.mp hy
    obtain ⟨X,hx,hz⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact sound (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
      (union_subset ((hs X hx a ha).1.trans inter_subset_right) sdiff_subset) hy
  intro Y hy hj
  obtain ⟨X,hx,hB,hN⟩ := fit_anchor hc hy
  have hi : X ∈ I := mem_filter.mpr ⟨hx,hB⟩
  have hl : ((Y \ X) ∩ P).card ≤ j :=
    (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans hj
  obtain ⟨a,ha,hsub⟩ := hY X hi (P ∩ (Y \ X))
    (inter_subset_inter Subset.rfl hN) (by rwa [inter_comm])
  refine mem_biUnion.mpr ⟨R X a,mem_biUnion.mpr ⟨X,hi,mem_image_of_mem _ ha⟩,accepts hy ?_⟩
  intro v hv
  by_cases hp : v ∈ P
  · exact mem_union_left _ (hsub (mem_inter.mpr ⟨hp,hv⟩))
  exact mem_union_right _ (mem_sdiff.mpr ⟨hN hv,hp⟩)

end
end Typical.Buckets
