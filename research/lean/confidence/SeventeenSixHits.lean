import SeventeenRows

/-!
# Counting disjoint four-element rows on eight labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset
open scoped Classical
universe v
variable {I : Type v}

/-- When two rows avoid at least two labels, their union is the whole
six-element remainder. The complementary pairs there are disjoint. -/
theorem six_hit_count {D : Finset (Finset I)} {S Q : Finset I}
    (hd : D.card = 6) (hs : S ⊆ Q) (hQ : Q.card = 8)
    (hl : ∀ A ∈ D, A ⊆ Q ∧ A.card = 4)
    (hp : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 2) :
    (D.filter fun A => Disjoint A S).card * S.card + S.card ≤ 8 := by
  let F := D.filter fun A => Disjoint A S
  let R := Q \ S
  change F.card * S.card + S.card ≤ 8
  have hr : R.card = 8 - S.card := by
    rw [show R = Q \ S from rfl,card_sdiff_of_subset hs,hQ]
  have hs' := (card_le_card hs).trans_eq hQ
  have hf (A) (ha : A ∈ F) : A ⊆ R ∧ A.card = 4 := by
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    obtain ⟨ht,he⟩ := hl A ha
    exact ⟨fun _ hi => mem_sdiff.mpr ⟨ht hi,disjoint_left.mp h hi⟩,he⟩
  by_cases h : S.card ≤ 1
  · have he : F.card ≤ 6 := (card_le_card (filter_subset _ _)).trans_eq hd
    have := Nat.mul_le_mul he h
    omega
  by_cases h' : F.card ≤ 1
  · by_cases hz : F.card = 0
    · rw [hz,zero_mul,zero_add]
      exact hs'
    obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    have hh := card_le_card (hf A ha).1
    rw [(hf A ha).2] at hh
    have := Nat.mul_le_mul_right S.card h'
    omega
  have hu (A) (ha : A ∈ F) (B) (hb : B ∈ F) (hne : A ≠ B) :
      A ∪ B = R ∧ R.card = 6 := by
    obtain ⟨hA,ea⟩ := hf A ha
    obtain ⟨hB,eb⟩ := hf B hb
    have hv := hp A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 hne
    have hw := card_union_add_card_inter A B
    have ht := union_subset hA hB
    have := card_le_card ht
    exact ⟨eq_of_subset_of_card_le ht (by omega),by omega⟩
  obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp (lt_of_not_ge h')
  have he := (hu A ha B hb hne).2
  have hd' : (F : Set (Finset I)).PairwiseDisjoint (fun C => R \ C) := by
    intro C hc E hd hne
    refine disjoint_left.mpr fun i hi hi' => ?_
    have hm : i ∈ C ∪ E := (hu C hc E hd hne).1.symm ▸ (mem_sdiff.mp hi).1
    exact (mem_union.mp hm).elim (mem_sdiff.mp hi).2 (mem_sdiff.mp hi').2
  have hx (C) (hc : C ∈ F) : (R \ C).card = 2 := by
    rw [card_sdiff_of_subset (hf C hc).1,he,(hf C hc).2]
  have ht : (F.biUnion fun C => R \ C).card ≤ R.card :=
    card_le_card (biUnion_subset.mpr fun _ _ => sdiff_subset)
  rw [card_biUnion hd',sum_congr rfl hx,sum_const,smul_eq_mul] at ht
  rw [show S.card = 2 by omega]
  omega

end Flagship.Containers.Routing.Precision.Spectrum.Split
