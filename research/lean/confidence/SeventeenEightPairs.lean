import SeventeenEightPoint

/-!
# Three complementary pairs of traces on a frame
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}

/-- Two distinct halves through a fixed label share another label.
Apply the intersection estimate to the second half's complement. -/
theorem Octet.common_two (a : Octet W w f T Q)
    (hp : RowAt f Q P) (he : P.card = 4) (hi : i ∈ P)
    (hr : RowAt f Q R) (hf : R.card = 4) (hi' : i ∈ R) : 1 < (P ∩ R).card := by
  have hn : P ≠ Q \ R := fun h => (mem_sdiff.mp (h ▸ hi : i ∈ Q \ R)).2 hi'
  have hh := a.two_inter hp he (a.other_half hr hf) hn
  have hu : P ⊆ (P ∩ R) ∪ (P ∩ (Q \ R)) := by
    intro j hj
    by_cases ht : j ∈ R
    · exact mem_union_left _ (mem_inter.mpr ⟨hj,ht⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hj,mem_sdiff.mpr ⟨hp.sub.1 hj,ht⟩⟩)
  have := (card_le_card hu).trans (card_union_le _ _)
  omega

theorem Octet.triple (a : Octet W w f T Q) :
    ∃ i ∈ Q, ∃ F : Finset (Finset I), F.card = 3 ∧
      ∀ P ∈ F, RowAt f Q P ∧ P.card = 4 ∧ i ∈ P := by
  obtain ⟨i,hi,h⟩ := a.point
  obtain ⟨j,hj,hj'⟩ := exists_mem_ne (show 1 < Q.card by rw [a.size]; decide) i
  obtain ⟨P,hp,he,hiP,_⟩ := h j hj (Ne.symm hj')
  obtain ⟨k,hk,hk'⟩ := exists_mem_ne (show 1 < P.card by omega) i
  obtain ⟨R,hr,hf,hiR,hkR⟩ := h k (hp.sub.1 hk) (Ne.symm hk')
  obtain ⟨l,hl,hl'⟩ := exists_mem_ne (a.common_two hp he hiP hr hf hiR) i
  obtain ⟨hlP,hlR⟩ := mem_inter.mp hl
  obtain ⟨S,hs,hg,hiS,hlS⟩ := h l (hp.sub.1 hlP) (Ne.symm hl')
  have hpr : P ≠ R := fun e => hkR (e ▸ hk)
  have hps : P ≠ S := fun e => hlS (e ▸ hlP)
  have hrs : R ≠ S := fun e => hlS (e ▸ hlR)
  refine ⟨i,hi,{P,R,S},?_,?_⟩
  · rw [card_insert_of_notMem (by simp [hpr,hps]),card_insert_of_notMem
      (by simp [hrs]),card_singleton]
  intro A ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨hp,he,hiP⟩
  · exact ⟨hr,hf,hiR⟩
  exact ⟨hs,hg,hiS⟩

theorem Octet.pairs (a : Octet W w f T Q) :
    ∃ D : Finset (Finset I), D.card = 6 ∧
      (∀ A ∈ D, RowAt f Q A ∧ A.card = 4) ∧ ∀ A ∈ D, Q \ A ∈ D := by
  obtain ⟨i,_,F,hf,h⟩ := a.triple
  let g := fun P : Finset I => Q \ P
  have he (P) (hp : P ∈ F) : g (g P) = P := Finset.sdiff_sdiff_eq_self (h P hp).1.sub.1
  have hj : Set.InjOn g (F : Set (Finset I)) :=
    fun P hp R hr eq => (he P hp).symm.trans ((congrArg g eq).trans (he R hr))
  have hd : Disjoint F (F.image g) := by
    refine disjoint_left.mpr fun A ha hh => ?_
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hh
    exact (mem_sdiff.mp (h _ ha).2.2).2 (h _ hp).2.2
  refine ⟨F ∪ F.image g,?_,?_,?_⟩
  · rw [card_union_of_disjoint hd,card_image_of_injOn hj,hf]
  · intro A ha
    rcases mem_union.mp ha with ha|ha
    · exact ⟨(h _ ha).1,(h _ ha).2.1⟩
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hr,hc,_⟩ := h P hp
    exact ⟨a.other_half hr hc,by unfold g;rw [card_sdiff_of_subset hr.sub.1,a.size,hc]⟩
  intro A ha
  rcases mem_union.mp ha with ha|ha
  · exact mem_union_right _ (mem_image_of_mem g ha)
  obtain ⟨P,hp,rfl⟩ := mem_image.mp ha
  exact mem_union_left _ ((he P hp).symm ▸ hp : g (g P) ∈ F)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
