import SeventeenSevenCoordinates

/-!
# Twelve marker tests for the seven cube labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven

structure SevenModel (f : I → Finset V) (Q : Finset I) (g : Fin 7 → I) : Prop where
  inj : Injective g
  image : univ.image g = Q
  rows : ∀ i : Fin 6, RowAt f Q ((side i).image g)
  cover : ∀ R, RowAt f Q R → 3 ≤ R.card → ∃ i : Fin 6, (side i).image g = R

theorem Seven.model (a : Seven W w f T Q) (ho : ∀ i, Pure H W w T (f i)) :
    ∃ g, SevenModel f Q g := by
  obtain ⟨A,hA,ha⟩ := a.first
  obtain ⟨B,hB,hb,hba⟩ := a.second ho hA ha
  obtain ⟨C,hC,hc,hs⟩ := a.third ho hA hB ha hb (Ne.symm hba)
  have hab := a.two_meet ho hA hB ha hb (Ne.symm hba)
  have hac : A ≠ C := by
    rintro rfl
    rw [show (A \ B) ∩ A = A \ B from
      Subset.antisymm inter_subset_left (subset_inter Subset.rfl sdiff_subset),
      card_sdiff,inter_comm B A,hab,ha] at hs
    omega
  have hbc : B ≠ C := by
    rintro rfl
    rw [disjoint_iff_inter_eq_empty.mp (show Disjoint (A \ B) B from
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'),card_empty] at hs
    omega
  obtain ⟨g,hi,he,eA,eB,eC⟩ := coordinates hA.sub.1 hB.sub.1 hC.sub.1 a.size ha hb hc hab
    (a.two_meet ho hA hC ha hc hac) (a.two_meet ho hB hC hb hc hbc) hs
  have e₁ : (side 0).image g = A := eA
  have e₂ : (side 1).image g = B := eB
  have e₃ : (side 2).image g = C := eC
  have e₄ : (side 3).image g = Q \ A := by
    rw [←he,←e₁,←image_sdiff _ _ hi,show side 3 = univ \ side 0 by decide]
  have e₅ : (side 4).image g = Q \ B := by
    rw [←he,←e₂,←image_sdiff _ _ hi,show side 4 = univ \ side 1 by decide]
  have e₆ : (side 5).image g = Q \ C := by
    rw [←he,←e₃,←image_sdiff _ _ hi,show side 5 = univ \ side 2 by decide]
  refine ⟨g,hi,he,?_,?_⟩
  · intro i
    fin_cases i
    · exact e₁.symm ▸ hA
    · exact e₂.symm ▸ hB
    · exact e₃.symm ▸ hC
    · exact e₄.symm ▸ a.four_three hA ha
    · exact e₅.symm ▸ a.four_three hB hb
    · exact e₆.symm ▸ a.four_three hC hc
  intro R hr h
  rcases a.classify hr with hl|⟨S,hS,hh,heq⟩
  · omega
  by_cases ht : S = A
  · subst S
    rcases heq with rfl|rfl
    · exact ⟨0,e₁⟩
    · exact ⟨3,e₄⟩
  by_cases ht' : S = B
  · subst S
    rcases heq with rfl|rfl
    · exact ⟨1,e₂⟩
    · exact ⟨4,e₅⟩
  by_cases ht'' : S = C
  · subst S
    rcases heq with rfl|rfl
    · exact ⟨2,e₃⟩
    · exact ⟨5,e₆⟩
  have hD : ∀ U ∈ ({S,A,B,C} : Finset (Finset I)), RowAt f Q U ∧ U.card = 4 := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨hS,hh⟩
    · exact ⟨hA,ha⟩
    · exact ⟨hB,hb⟩
    · exact ⟨hC,hc⟩
  exact (a.at_most_three ho hD (by simp [ht,ht',ht'',Ne.symm hba,hac,hbc])).elim

theorem Failure.seven_special (a : Failure W w f T J 4) (ho : ∀ i, Pure H W w T (f i))
    (hn : J.card = 17) (hq : RowAt f J Q) (he : Q.card = 7)
    (hz : left W w f T Q < 7/2) :
    ∃ E ⊆ Q, E.card = 3 ∧ ∀ S, RowAt f Q S → S.card + (E ∩ S).card ≤ 5 := by
  obtain ⟨g,b⟩ := (a.seven ho hn hq he hz).model ho
  let D : Finset (Fin 7) := {3,5,6}
  refine ⟨D.image g,by rw [←b.image];exact image_mono g (subset_univ _),
    by rw [card_image_of_injective _ b.inj];decide,?_⟩
  intro S hs
  by_cases hl : S.card ≤ 2
  · have ht : (D.image g ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  obtain ⟨i,rfl⟩ := b.cover _ hs (by omega)
  rw [←image_inter _ _ b.inj,card_image_of_injective _ b.inj,card_image_of_injective _ b.inj]
  exact (show ∀ i, (side i).card + (D ∩ side i).card ≤ 5 by decide) i

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
