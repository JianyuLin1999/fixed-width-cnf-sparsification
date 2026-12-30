import SixtyFivePattern

/-!
# A half measure on seven labels below price four
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

/-- The two samples may overlap. An element of both is counted twice. -/
def HalfSample (f : I → Finset V) (A : Finset I) : Prop :=
  ∃ B ⊆ A, ∃ C ⊆ A, 0 < B.card + C.card ∧
    ∀ R, RowAt f A R → 2 * ((B ∩ R).card + (C ∩ R).card) ≤ B.card + C.card

theorem HalfSample.single (hb : B ⊆ A) (hne : B.Nonempty)
    (h : ∀ R, RowAt f A R → 2 * (B ∩ R).card ≤ B.card) : HalfSample f A := by
  exact ⟨B,hb,∅,empty_subset _,by simpa using card_pos.mpr hne,by simpa using h⟩

theorem Family.constant_four (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f J)
    (he : J.card = 7) (hz : left W w f T J < 4) :
    ∃ i ∈ J, (∀ A, RowAt f J A → A.card = 4 → i ∈ A) ∨
      (∀ A, RowAt f J A → A.card = 4 → i ∉ A) := by
  by_contra! h
  let F := fun A => RowAt f J A ∧ A.card = 4
  apply SevenPattern.impossible (J:=J) (F:=F)
  refine ⟨he,fun h => h.1.sub.1,fun h => h.2,?_,?_,?_,?_⟩
  · intro A B ha hb hn
    by_contra! ht
    have ht' : (A ∩ B).card < A.card := card_lt_card ⟨inter_subset_left,fun h =>
      hn (eq_of_subset_of_card_le (h.trans inter_subset_right) (by rw [ha.2,hb.2]))⟩
    have h₁ := hb.1.tri_trace ha.1.sub.1 (by omega) ht'
    have h₂ := a.three_strict ho (hs.sub (h₁.sub.1.trans ha.1.sub.1)) ht
    linarith only [hz,h₂,a.price_drop ha.1,a.price_drop h₁]
  · intro A i ha hi
    obtain ⟨j,hj,_,hn⟩ := a.four_antipode ho (hs.sub ha.1.sub.1) ha.2
      (by linarith only [hz,a.price_drop ha.1]) hi
    refine ⟨j,hj,fun B hb hne => ?_⟩
    have ht : 2 < left W w f T B :=
      a.three_strict ho (hs.sub hb.1.sub.1) (by rw [hb.2];decide)
    have hx := left_drop (W:=W) (w:=w) (T:=T) hb.1 (le_refl _)
    refine a.split_antipode ha.1.sub.1 hi hj hn hb.1 (by linarith only [ht,hx,hz]) ?_
      (fun h => hne (eq_of_subset_of_card_le h (by rw [ha.2,hb.2])))
    have hu := card_union_add_card_inter A B
    rw [ha.2,hb.2] at hu
    have := card_le_card (union_subset ha.1.sub.1 hb.1.sub.1)
    exact card_pos.mp (by omega)
  · intro i hi
    obtain ⟨A,ha,he',hi'⟩ := (h i hi).2
    exact ⟨A,⟨ha,he'⟩,hi'⟩
  intro i hi
  obtain ⟨A,ha,he',hi'⟩ := (h i hi).1
  exact ⟨A,⟨ha,he'⟩,hi'⟩

theorem Family.balance_seven (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f J)
    (he : J.card = 7) (hz : left W w f T J < 4) : HalfSample f J := by
  have size (R) (hr : RowAt f J R) : R.card ≤ 4 :=
    a.four_below_three (by linarith only [hz,a.price_drop hr])
  obtain ⟨i,hi,h⟩ := a.constant_four ho hs he hz
  rcases h with h|h
  · have hc : (J.erase i).card = 6 := by rw [card_erase_of_mem hi,he]
    apply HalfSample.single (erase_subset i J) (card_pos.mp (by omega))
    intro R hr
    have ht := size R hr
    by_cases e : R.card = 4
    · have hl : (J.erase i ∩ R).card < R.card :=
        card_lt_card ⟨inter_subset_right,fun hu =>
          (notMem_erase i J) (mem_inter.mp (hu (h R hr e))).1⟩
      omega
    have := card_le_card (inter_subset_right : J.erase i ∩ R ⊆ R)
    omega
  refine ⟨J,Subset.rfl,{i},singleton_subset_iff.mpr hi,by rw [he,card_singleton];decide,?_⟩
  intro R hr
  rw [inter_eq_right.mpr hr.sub.1,card_singleton]
  have ht := size R hr
  by_cases e : R.card = 4
  · rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr (h R hr e)),card_empty]
    omega
  have hu := card_le_card (inter_subset_left : {i} ∩ R ⊆ ({i} : Finset I))
  rw [card_singleton] at hu
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
