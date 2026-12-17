import NoAnchor

/-!
# A counting principle for an adaptive remainder

A bounded list of forbidden regions is allowed. The support may be
chosen after seeing the graph, all the regions and this list.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n j s : ℕ} {H R : Graph n 2} {U : Point n} {x y z d a b T : ℝ}
variable {I J : Finset (Graph n 2)}

def portion (H R : Graph n 2) (U : Point n) (v : Fin n) :=
  R ∩ edges n 2 U ∩ pairRow H {v}

def part (H R : Graph n 2) (j : ℕ) (x : ℝ) :=
  family H ∅ R j x

structure Listed (H : Graph n 2) (I : Finset (Graph n 2)) (s j : ℕ) (x d T : ℝ) : Prop where
  count : I.card ≤ n
  small : ∀ R ∈ I, R ∈ regions n 2 s ∧ (R.card:ℝ) ≤ d*n.choose 2
  loss : ((layer j H \ I.biUnion (fun R => part H R j x)).card:ℝ) ≤ T

theorem part_mono (h : x ≤ y) : part H R j x ⊆ part H R j y :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans h⟩

theorem part_inside (h : x ≤ y) :
    Dense.inside H U j ∩ part H R j x ⊆ part H (R ∩ edges n 2 U) j y := by
  intro X hx
  obtain ⟨hx,hp⟩ := mem_inter.mp hx
  obtain ⟨hg,hd⟩ := mem_filter.mp hp
  have hs := edges_mono (k:=2) (Dense.mem_inside.mp hx).1
  have he : edges n 2 X \ (R ∩ edges n 2 U) = edges n 2 X \ R := by
    apply Subset.antisymm
    · intro e h
      obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨hm,fun h => hn (mem_inter.mpr ⟨h,hs hm⟩)⟩
    exact sdiff_subset_sdiff Subset.rfl inter_subset_left
  refine mem_filter.mpr ⟨hg,?_⟩
  rw [density,missing,misses,he]
  exact hd.trans h

theorem cover_inside (hl : Listed H I s j x d T) (U : Point n) :
    ((Dense.inside H U j).card:ℝ) ≤ T +
      ∑ R ∈ I, ((Dense.inside H U j ∩ part H R j x).card:ℝ) := by
  let S := Dense.inside H U j
  let A := I.biUnion fun R => part H R j x
  have h : S ⊆ layer j H := by
    intro X hx
    obtain ⟨_,hc,he⟩ := Dense.mem_inside.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hc⟩
  have hs : S ⊆ (layer j H \ A) ∪ I.biUnion (fun R => S ∩ part H R j x) := by
    intro X hx
    by_cases ha : X ∈ A
    · obtain ⟨R,hr,hp⟩ := mem_biUnion.mp ha
      exact mem_union_right _ (mem_biUnion.mpr ⟨R,hr,mem_inter.mpr ⟨hx,hp⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h hx,ha⟩)
  apply (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))).trans
  rw [Nat.cast_add,Nat.cast_sum]
  exact add_le_add hl.loss le_rfl

theorem force (hl : Listed H I s j x d T)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : ∀ R ∈ I, ((part H R j x).card:ℝ) ≤ b)
    (h₁ : ∀ R ∈ I, (∀ v ∈ U, ((portion H R U v).card:ℝ) ≤ z/4*n.choose 2) →
      ((Dense.inside H U j ∩ part H R j x).card:ℝ) ≤ a)
    (hbig : T + (n*a + J.card*b) < ((Dense.inside H U j).card:ℝ)) :
    ∃ R ∈ I, R ∉ J ∧ ∃ v ∈ U, z/4*n.choose 2 < ((portion H R U v).card:ℝ) := by
  by_contra! hn
  apply hbig.not_ge
  apply (cover_inside hl U).trans
  apply add_le_add le_rfl
  have hh (R) (hr : R ∈ I) :
      ((Dense.inside H U j ∩ part H R j x).card:ℝ) ≤ a + if R ∈ J then b else 0 := by
    split
    · exact ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (h₀ R hr)).trans
        (le_add_of_nonneg_left ha)
    · rename_i h
      rw [add_zero]
      exact h₁ R hr (hn R hr h)
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.count) ha)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (show I.filter (· ∈ J) ⊆ J from fun _ h => (mem_filter.mp h).2))) hb)

end
end Typical.FirstWindow
