import SeventeenSevenTriple

/-!
# A single complementary split does not suffice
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
variable {A B : Finset I}

theorem first (a : Seven W w f T Q) : ∃ A, RowAt f Q A ∧ A.card = 4 := by
  by_contra! hn
  have hm (R) (hr : RowAt f Q R) : R.card ≤ 2 := by
    by_contra! hb
    have ht := a.small _ hr
    have h := hn R hr
    exact hn _ (a.three_four hr (by omega)) (by rw [card_sdiff_of_subset hr.sub.1,a.size];omega)
  by_cases h : ∃ R, RowAt f Q R ∧ 1 < R.card
  · obtain ⟨R,hr,he⟩ := h
    have ht := a.fam.cover hr (b:=2) fun S hs _ => by exact_mod_cast hm S hs
    have hi : R.card = 2 := le_antisymm (hm R hr) he
    rw [a.size,hi] at ht
    norm_num at ht
    have hl : 1 < left W w f T R :=
      lt_of_not_ge fun h => he.not_ge (a.fam.cut_base (a.sep.sub hr.sub.1) h)
    linarith only [ht,hl,a.low,left_drop (W:=W) (w:=w) (T:=T) hr (le_refl _)]
  obtain ⟨R,hr⟩ := a.fam.exists_row (show 1 < Q.card by rw [a.size];decide)
  push Not at h
  have ht := a.fam.cover hr (b:=1) fun S hs _ => by exact_mod_cast h S hs
  have hi : (R.card:ℝ) ≤ 1 := by exact_mod_cast h R hr
  rw [a.size] at ht
  norm_num at ht
  linarith only [ht,hi,a.low,a.fam.remaining hr.ne,left_drop (W:=W) (w:=w) (T:=T) hr (le_refl _)]

theorem classify (a : Seven W w f T Q) (hr : RowAt f Q R) :
    R.card ≤ 2 ∨ ∃ A, RowAt f Q A ∧ A.card = 4 ∧ (R = A ∨ R = Q \ A) := by
  have ht := a.small _ hr
  by_cases h : R.card = 3
  · exact Or.inr ⟨_,a.three_four hr h,by rw [card_sdiff_of_subset hr.sub.1,a.size,h],
      Or.inr (Finset.sdiff_sdiff_eq_self hr.sub.1).symm⟩
  by_cases he : R.card = 4
  · exact Or.inr ⟨_,hr,he,Or.inl rfl⟩
  exact Or.inl (by omega)

theorem cap_one (hA : RowAt f Q A) (hB : B = Q \ A)
    (ha : A.card = 4) (hb : B.card = 3) (hq : Q.card = 7)
    (hr : RowAt f Q R) (hc : R.card ≤ 2 ∨ R = A ∨ R = B) :
    18 * ask B A R + 32 * ask A B R + 21 * diff A R + 28 * diff B R ≤ 24 * buy Q R := by
  have h : (A ∩ R).card + (B ∩ R).card = R.card := by
    rw [←card_union_of_disjoint (show Disjoint (A ∩ R) (B ∩ R) from
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (show _ ∈ Q \ A from hB ▸
      (mem_inter.mp h').1)).2 (mem_inter.mp h).1),←union_inter_distrib_right,hB,
      union_sdiff_of_subset hA.sub.1]
    exact congrArg card (Subset.antisymm inter_subset_right (subset_inter hr.sub.1 Subset.rfl))
  have ha' : (A \ R).card = 4 - (A ∩ R).card := by rw [card_sdiff,inter_comm R A,ha]
  have hb' : (B \ R).card = 3 - (B ∩ R).card := by rw [card_sdiff,inter_comm R B,hb]
  have hd : (A ∩ R).card + (B ∩ R).card ≤ 2 ∨
      ((A ∩ R).card = 4 ∧ (B ∩ R).card = 0) ∨
      ((A ∩ R).card = 0 ∧ (B ∩ R).card = 3) := by
    rcases hc with h'|rfl|rfl
    · omega
    · rw [inter_self] at h ⊢; omega
    · rw [inter_self] at h ⊢; omega
  simp only [ask,diff,buy,ha',hb',card_sdiff_of_subset hr.sub.1,hq,←h,
    disjoint_iff_inter_eq_empty,←card_eq_zero]
  rcases hd with h'|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hx : (A ∩ R).card ≤ 2 := by omega
    interval_cases h₁ : (A ∩ R).card <;>
      have hy : (B ∩ R).card ≤ 2 := by omega
    all_goals interval_cases h₂ : (B ∩ R).card <;> norm_num <;> omega
  · norm_num [h₁,h₂]
  · norm_num [h₁,h₂]

theorem second (a : Seven W w f T Q) (ho : ∀ i, Pure H W w T (f i))
    (hA : RowAt f Q A) (ha : A.card = 4) :
    ∃ B, RowAt f Q B ∧ B.card = 4 ∧ B ≠ A := by
  by_contra! hn
  let B := Q \ A
  have hB := a.four_three hA ha
  have hb : B.card = 3 := by unfold B;rw [card_sdiff_of_subset hA.sub.1,a.size,ha]
  have hd : Disjoint A B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have h₁ := a.units hA (show B ⊆ Q from sdiff_subset) hd
  have h₂ := a.units (show RowAt f Q B from hB) hA.sub.1 hd.symm
  have h₃ := a.differences ho hA.sub.1
  have h₄ := a.differences ho (show B ⊆ Q from sdiff_subset)
  have h₅ := a.purchases (Subset.rfl : Q ⊆ Q)
  have hh := a.billed (g:=fun R => 18 * ask B A R + 32 * ask A B R + 21 * diff A R + 28 * diff B R)
    (h:=fun R => 24 * buy Q R) (by
      intro R hr
      refine cap_one hA rfl ha hb a.size hr ?_
      rcases a.classify hr with h|⟨S,hs,he,h⟩
      · exact Or.inl h
      rw [hn S hs he] at h
      exact Or.inr h)
  simp only [bill_add,bill_mul] at hh
  rw [hb] at h₁ h₄
  rw [ha] at h₂ h₃
  rw [a.size] at h₅
  push_cast at h₁ h₂ h₃ h₄ h₅
  linarith only [hh,h₁,h₂,h₃,h₄,h₅,a.low]

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
