import SeventeenSevenOne

/-!
# Two cuts leave three pairs. A third cut must separate each of them
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

namespace Seven
variable {A B X Y Z : Finset I}

theorem two_meet (a : Seven W w f T Q) (ho : ∀ i, Pure H W w T (f i))
    (hA : RowAt f Q A) (hB : RowAt f Q B) (ha : A.card = 4) (hb : B.card = 4)
    (hne : A ≠ B) : (A ∩ B).card = 2 := by
  have hu := a.meet hA hB hne
  by_contra hh
  have h : Q ⊆ A ∪ B := by
    have := card_union_add_card_inter A B
    exact (eq_of_subset_of_card_le (union_subset hA.sub.1 hB.sub.1)
      (by rw [a.size];omega)).symm.subset
  linarith only [a.fam.tri_price ho a.sep a.size hA hB ha hb h,a.low]

theorem pair_cap (hx : X.card = 2) (hy : Y.card = 2) (hz : Z.card = 2)
    (dx : Disjoint X Z) (dy : Disjoint Y Z) (d : Disjoint X Y)
    (xa : X ⊆ A) (yb : Y ⊆ B) (sa : Z ⊆ A) (sb : Z ⊆ B) (hr : R.card ≤ 2 ∨
      ((X ∩ R).card ≠ 1 ∧ (Y ∩ R).card ≠ 1)) :
    ask B X R + ask A Y R + diff X R + diff Y R ≤ buy Z R := by
  have hl : (X ∩ R).card + (Y ∩ R).card + (Z ∩ R).card ≤ R.card := by
    have he : Disjoint ((X ∩ R) ∪ (Y ∩ R)) (Z ∩ R) :=
      (disjoint_union_left.mpr ⟨dx.mono_left inter_subset_left,
        dy.mono_left inter_subset_left⟩).mono_right inter_subset_left
    rw [←card_union_of_disjoint ((d.mono_left inter_subset_left).mono_right inter_subset_left),
      ←card_union_of_disjoint he]
    exact card_le_card (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
  have hx' := (card_le_card (show X ∩ R ⊆ X from inter_subset_left)).trans_eq hx
  have hy' := (card_le_card (show Y ∩ R ⊆ Y from inter_subset_left)).trans_eq hy
  have hz' := (card_le_card (show Z ∩ R ⊆ Z from inter_subset_left)).trans_eq hz
  have hu (T : Finset I) (st : Z ⊆ T) {U : Finset I} (ut : U ⊆ T) (G : Finset I) :
      ask T G R ≤ (if (Z ∩ R).card = 0 ∧ (U ∩ R).card = 0 then ((G ∩ R).card:ℝ) else 0) := by
    unfold ask
    split
    next h =>
      rw [disjoint_iff_inter_eq_empty.mp (h.mono_left st),disjoint_iff_inter_eq_empty.mp (h.mono_left ut),card_empty,if_pos ⟨rfl,rfl⟩]
    split <;> positivity
  have hd (U : Finset I) (he : U.card = 2) : (U \ R).card = 2 - (U ∩ R).card :=
    by rw [card_sdiff,inter_comm R U,he]
  refine le_trans (add_le_add (add_le_add (add_le_add (hu B sb yb X) (hu A sa xa Y))
    (le_refl _)) (le_refl _)) ?_
  simp only [diff,buy,hd X hx,hd Y hy,hd Z hz]
  interval_cases (X ∩ R).card <;> interval_cases (Y ∩ R).card <;>
    interval_cases (Z ∩ R).card <;> norm_num <;> omega

theorem third (a : Seven W w f T Q) (ho : ∀ i, Pure H W w T (f i))
    (hA : RowAt f Q A) (hB : RowAt f Q B) (ha : A.card = 4) (hb : B.card = 4)
    (hne : A ≠ B) : ∃ C, RowAt f Q C ∧ C.card = 4 ∧ ((A \ B) ∩ C).card = 1 := by
  let X := A \ B
  let Y := B \ A
  let Z := A ∩ B
  have hz : Z.card = 2 := a.two_meet ho hA hB ha hb hne
  have hx : X.card = 2 := by unfold X; unfold Z at hz;rw [card_sdiff,inter_comm B A,ha,hz]
  have hy : Y.card = 2 := by unfold Y; unfold Z at hz;rw [card_sdiff,hb,hz]
  have dx : Disjoint B X := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have dy : Disjoint A Y := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have sx : X ⊆ Q := sdiff_subset.trans hA.sub.1
  have sy : Y ⊆ Q := sdiff_subset.trans hB.sub.1
  by_contra! hn
  have hs (C) (hr : RowAt f Q C) (hc : C.card = 4) :
      (X ∩ C).card ≠ 1 ∧ (Y ∩ C).card ≠ 1 := by
    refine ⟨hn _ hr hc,?_⟩
    by_cases hca : C = A
    · rw [hca,disjoint_iff_inter_eq_empty.mp dy.symm];simp
    by_cases hcb : C = B
    · rw [hcb,show Y ∩ B = Y from
        Subset.antisymm inter_subset_left (subset_inter Subset.rfl sdiff_subset),hy]
      decide
    have rel (F G : Finset I) : ((F \ G) ∩ C).card + ((F ∩ G) ∩ C).card = (F ∩ C).card := by
      rw [←card_union_of_disjoint (show Disjoint ((F \ G) ∩ C) ((F ∩ G) ∩ C) from
        disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_inter.mp h).1).2
          (mem_inter.mp (mem_inter.mp h').1).2),←union_inter_distrib_right,sdiff_union_inter]
    have h₁ := rel A B
    have h₂ := rel B A
    rw [inter_comm B A] at h₂
    rw [a.two_meet ho hA hr ha hc (Ne.symm hca)] at h₁
    rw [a.two_meet ho hB hr hb hc (Ne.symm hcb)] at h₂
    have ht := hn C hr hc
    unfold Y
    omega
  have hh := a.billed (g:=fun R => ask B X R + ask A Y R + diff X R + diff Y R)
    (h:=fun R => buy Z R) (by
      intro R hr
      refine pair_cap hx hy hz (dx.symm.mono_right inter_subset_right)
        (dy.symm.mono_right inter_subset_left) (dx.symm.mono_right sdiff_subset)
        sdiff_subset sdiff_subset inter_subset_left inter_subset_right ?_
      rcases a.classify hr with h|⟨C,hC,hc,h|h⟩
      · exact Or.inl h
      · rw [h];exact Or.inr (hs C hC hc)
      rw [h]
      have aux (U : Finset I) (su : U ⊆ Q) (he : U.card = 2)
          (hU : (U ∩ C).card ≠ 1) : (U ∩ (Q \ C)).card ≠ 1 := by
        have ht : U ∩ (Q \ C) = U \ C := by
          ext i
          by_cases hu : i ∈ U
          · simp [hu,su hu]
          simp [hu]
        rw [ht,card_sdiff,inter_comm C U]
        omega
      exact Or.inr ⟨aux X sx hx (hs C hC hc).1,aux Y sy hy (hs C hC hc).2⟩)
  simp only [bill_add] at hh
  have h₁ := a.units hB sx dx
  have h₂ := a.units hA sy dy
  have h₃ := a.differences ho sx
  have h₄ := a.differences ho sy
  have h₅ := a.purchases (show Z ⊆ Q from inter_subset_left.trans hA.sub.1)
  rw [hx] at h₁ h₃
  rw [hy] at h₂ h₄
  rw [hz] at h₅
  push_cast at h₁ h₂ h₃ h₄ h₅
  linarith only [hh,h₁,h₂,h₃,h₄,h₅,a.low]

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
