import QuadAxesCount

/-!
# Three points are avoided by at most three sides
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

variable {A B C X Y : Finset I}

theorem QuadLow.common (a : QuadLow W w f T Q) (ha : A ∈ quadAll f Q)
    (hb : B ∈ quadAll f Q) (hn : A ≠ B) : (A ∩ B).card ≤ 4 := by
  obtain ⟨ha,he⟩ := mem_quadAll.mp ha
  obtain ⟨hb,hf⟩ := mem_quadAll.mp hb
  by_contra! ht
  have hr : RowAt f A (A ∩ B) := by
    obtain ⟨v,hv⟩ := hb.witness
    refine ⟨⟨inter_subset_left,fun h => hn (eq_of_subset_of_card_le
      (h.trans inter_subset_right) (by omega))⟩,card_pos.mp (by omega),v,?_⟩
    rw [omissions_inside ha.sub.1,hv]
  exact (Nat.not_lt.mpr ((a.oct ha he).small _ hr)) ht

theorem QuadLow.limit_three (a : QuadLow W w f T Q) (hr : RowAt f Q R)
    (he : 3 ≤ R.card) : (octMiss (quadAll f Q) R).card ≤ 3 := by
  let E := octMiss (quadAll f Q) R
  change E.card ≤ 3
  rcases E.eq_empty_or_nonempty with h|⟨A,ha⟩
  · rw [h,card_empty];decide
  obtain ⟨ha₀,hd⟩ := mem_filter.mp ha
  have hu := a.compl A ha₀
  let U := Q \ A
  have hs : R ⊆ U := fun i hi => mem_sdiff.mpr ⟨hr.sub.1 hi,fun h => disjoint_left.mp hd h hi⟩
  obtain ⟨hu₀,hu₁⟩ := mem_quadAll.mp hu
  have b := a.oct hu₀ hu₁
  let F := E.erase A
  have hB (B) (hb : B ∈ F) : (A ∩ B).card = 4 ∧ (U ∩ B).card = 4 ∧
      RowAt f U (U ∩ B) ∧ U ∩ B ⊆ U \ R := by
    obtain ⟨hn,hb⟩ := mem_erase.mp hb
    obtain ⟨hb,hd'⟩ := mem_filter.mp hb
    have hn' : U ≠ B := by
      obtain ⟨i,hi⟩ := hr.ne
      exact fun h => disjoint_left.mp hd' (h ▸ hs hi) hi
    have h₁ := a.common ha₀ hb (Ne.symm hn)
    have h₂ : (U ∩ B).card ≤ 4 := a.common hu hb hn'
    obtain ⟨hr,hc⟩ := mem_quadAll.mp hb
    have h₃ : B ⊆ (A ∩ B) ∪ (U ∩ B) := by
      intro i hi
      by_cases h : i ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨h,hi⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hr.sub.1 hi,h⟩,hi⟩)
    have := (card_le_card h₃).trans (card_union_le _ _)
    refine ⟨by omega,by omega,?_,fun _ h => mem_sdiff.mpr
      ⟨(mem_inter.mp h).1,disjoint_left.mp hd' (mem_inter.mp h).2⟩⟩
    obtain ⟨v,hv⟩ := hr.witness
    have h₄ : U.card = 8 := hu₁
    refine ⟨⟨inter_subset_left,fun h => ?_⟩,card_pos.mp (by omega),v,?_⟩
    · have := card_le_card h
      omega
    rw [omissions_inside hu₀.sub.1,hv]
  have hd' : (F : Set (Finset I)).PairwiseDisjoint (fun B => A ∩ B) := by
    intro B hb C hc hn
    obtain ⟨_,hb₁,hb₂,hb₃⟩ := hB B hb
    obtain ⟨_,hc₁,hc₂,hc₃⟩ := hB C hc
    have ht : U ∩ B = U ∩ C := by
      by_contra h
      have h₁ := b.two_inter hb₂ hb₁ hc₂ h
      have h₂ := card_le_card (union_subset hb₃ hc₃)
      have h₄ : U.card = 8 := hu₁
      rw [card_sdiff_of_subset hs,h₄] at h₂
      have := card_union_add_card_inter (U ∩ B) (U ∩ C)
      omega
    have h₁ := a.common (mem_filter.mp (mem_of_mem_erase hb)).1
      (mem_filter.mp (mem_of_mem_erase hc)).1 hn
    have h₂ : U ∩ B ⊆ B ∩ C :=
      subset_inter inter_subset_right (by rw [ht]; exact inter_subset_right)
    have h₃ := eq_of_subset_of_card_le h₂ (h₁.trans_eq hb₁.symm)
    refine disjoint_left.mpr fun i hi hi' => ?_
    have hi'' : i ∈ B ∩ C := mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp hi').2⟩
    rw [←h₃] at hi''
    exact (mem_sdiff.mp (mem_inter.mp hi'').1).2 (mem_inter.mp hi).1
  have ht : (F.biUnion fun B => A ∩ B).card ≤ A.card :=
    card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)
  rw [card_biUnion hd',sum_congr rfl (fun B hb => (hB B hb).1),sum_const,
    smul_eq_mul,(mem_quadAll.mp ha₀).2] at ht
  have hf : F.card = E.card - 1 := card_erase_of_mem ha
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
