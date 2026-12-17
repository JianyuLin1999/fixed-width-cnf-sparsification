import MaskSubset

/-!
# Combining a family of anchors into a single sound cover
-/
namespace Typical.Tables
open Finset Extensions Signal Induced Links Filter Blocks
open scoped Classical Topology
noncomputable section
variable {n k Q t j J M p m : ℕ} {X Y U : Point n} {H : Graph n 2}

def Solves (H : Graph n 2) (Q J j M : ℕ) : Prop :=
  ∃ A ⊆ dict n 2 Q, A.card ≤ M ∧ A.biUnion id ⊆ solutions (edges n 2) H ∧
    ∀ Y ∈ solutions (edges n 2) H, J ≤ Y.card → Y.card ≤ j → Y ∈ A.biUnion id

theorem Solves.more (h : Solves H Q J j M) (hm : M ≤ p) : Solves H Q J j p := by
  obtain ⟨A,hA,hM,h⟩ := h
  exact ⟨A,hA,hM.trans hm,h⟩

theorem Solves.union (h : Solves H Q 0 J M) (g : Solves H Q J j p) :
    Solves H Q 0 j (M+p) := by
  obtain ⟨A,hA,ha,hs,h₁⟩ := h
  obtain ⟨B,hB,hb,ht,h₂⟩ := g
  refine ⟨A ∪ B,union_subset hA hB,(card_union_le _ _).trans (Nat.add_le_add ha hb),?_,?_⟩
  · rw [union_biUnion]
    exact union_subset hs ht
  intro Y hy _ hj
  rw [union_biUnion]
  rcases le_total Y.card J with h|h
  · exact mem_union_left _ (h₁ _ hy (Nat.zero_le _) h)
  exact mem_union_right _ (h₂ _ hy h hj)

theorem Solves.represents (h : Solves H Q 0 j M) {δ : ℝ}
    (he : ((tail j H).card:ℝ) ≤ δ*(solutions (edges n 2) H).card) :
    Typical.represents (dict n 2 Q) M δ (solutions (edges n 2) H) := by
  obtain ⟨A,hA,ha,hs,h⟩ := h
  refine ⟨A,hA,ha,?_⟩
  rw [distance,sdiff_eq_empty_iff_subset.mpr hs,card_empty,Nat.add_zero]
  apply le_trans _ he
  apply Nat.cast_le.mpr
  apply card_le_card
  intro Y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  exact mem_filter.mpr ⟨hy,lt_of_not_ge (fun hi => hn (h Y hy (Nat.zero_le _) hi))⟩

theorem remainder (hy : Y ∈ solutions (edges n 2) H) (h : X ⊆ Y ∨ Y ⊆ X) :
    Y \ X ⊆ nexts H X := by
  rcases h with h|h
  · apply grows_sub (p:=(Y \ X).card)
    apply mem_grows.mpr
    rw [fresh,union_sdiff_of_subset h]
    exact ⟨rfl,disjoint_sdiff,sdiff_subset.trans (mem_filter.mp hy).2⟩
  rw [sdiff_eq_empty_iff_subset.mpr h]
  exact empty_subset _

theorem assemble (A : Finset (Point n))
    (hA : ∀ X ∈ A, edges n 2 X ⊆ H)
    (hcov : ∀ X ∈ A, Covers (nexts H X) j t M)
    (ht : t.choose 2 ≤ Q)
    (h : ∀ Y ∈ solutions (edges n 2) H, J ≤ Y.card → Y.card ≤ j →
      ∃ X ∈ A, X ⊆ Y ∨ Y ⊆ X) :
    Solves H Q J j (A.card*M) := by
  unfold Covers at hcov
  choose! F hF hs hc using hcov
  let B := fun X => (F X).image fun a => reply (X,a) H
  refine ⟨A.biUnion B,?_,?_,?_,?_⟩
  · intro W hw
    obtain ⟨X,hx,hw⟩ := mem_biUnion.mp hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact one_mem X a H ((Nat.choose_le_choose _ (hs X hx a ha).2).trans ht)
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun X (hx : X ∈ A) =>
      show (B X).card ≤ M from card_image_le.trans (hF X hx))).trans_eq
    rw [sum_const,smul_eq_mul]
  · intro Y hy
    obtain ⟨W,hw,hy⟩ := mem_biUnion.mp hy
    obtain ⟨X,hx,hw⟩ := mem_biUnion.mp hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact sound (hA X hx) (hs X hx a ha).1 hy
  intro Y hy hJ hj
  obtain ⟨X,hx,hXY⟩ := h Y hy hJ hj
  obtain ⟨a,ha,hY⟩ := hc X hx _ (remainder hy hXY) ((card_le_card sdiff_subset).trans hj)
  exact mem_biUnion.mpr ⟨reply (X,a) H,mem_biUnion.mpr
    ⟨X,hx,mem_image_of_mem _ ha⟩,accepts hy hY⟩

end
end Typical.Tables
