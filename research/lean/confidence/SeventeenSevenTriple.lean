import SeventeenSevenDifference

/-!
# When a triple lacks its four-point opposite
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

theorem erased (a : Seven W w f T Q) (hA : RowAt f Q A) (ha : A.card = 3)
    (hn : ¬ RowAt f Q (Q \ A)) (i) (hi : i ∈ Q \ A) :
    RowAt f Q ((Q \ A).erase i) := by
  let B := Q \ A
  change ¬RowAt f Q B at hn
  have hb : B.card = 4 := by unfold B; rw [card_sdiff_of_subset hA.sub.1,a.size,ha]
  change i ∈ B at hi
  have hd : Disjoint A (B.erase i) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_of_mem_erase h')).2 h
  by_contra hh
  have h := a.fam.row_test hA ((erase_subset i B).trans sdiff_subset) hd (k:=2) (by
    intro R hr hR
    have hs : R ⊆ B := fun _ h =>
      mem_sdiff.mpr ⟨hr.sub.1 h,fun t => disjoint_left.mp hR t h⟩
    have hc := card_lt_card (show R ⊂ B from
      ⟨hs,fun h => hn ((Subset.antisymm hs h) ▸ hr)⟩)
    by_contra! ht
    have hx : B.erase i ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
    have hy : R = B.erase i := eq_of_subset_of_card_le
      (hx ▸ (show B.erase i ∩ R ⊆ B.erase i from inter_subset_left))
      (by have := card_le_card (show B.erase i ∩ R ⊆ R from inter_subset_right); rw [card_erase_of_mem hi];omega)
    exact hh (hy ▸ hr))
  rw [card_erase_of_mem hi,hb] at h
  norm_num at h
  linarith only [h,a.cheap hA ha.ge]

def eraseBill (B Q R : Finset I) (i : I) : ℝ :=
  ask (B.erase i) Q R + 6 * ask (B.erase i) {i} R

theorem erase_cap (a : Seven W w f T Q) (hA : RowAt f Q A) (ha : A.card = 3)
    (hn : ¬ RowAt f Q (Q \ A)) (hr : RowAt f Q R) :
    ask A (Q \ A) R + (∑ i ∈ Q \ A, eraseBill (Q \ A) Q R i) ≤ 3 * buy (Q \ A) R := by
  let B := Q \ A
  change ¬RowAt f Q B at hn
  change ask A B R + (∑ i ∈ B, eraseBill B Q R i) ≤ 3 * buy B R
  have hb : B.card = 4 := by unfold B; rw [card_sdiff_of_subset hA.sub.1,a.size,ha]
  have he : (B \ R).card + (B ∩ R).card = 4 := by
    rw [card_sdiff,inter_comm R B]
    have := card_le_card (show B ∩ R ⊆ B from inter_subset_left)
    omega
  have hc : (B ∩ R).card ≤ 3 := by
    by_contra! hh
    have hs : B ⊆ R := (eq_of_subset_of_card_le
      (show B ∩ R ⊆ B from inter_subset_left) (by omega)) ▸ inter_subset_right
    exact hn ((eq_of_subset_of_card_le hs (by rw [hb];exact a.small _ hr)).symm ▸ hr)
  have hq : Q ∩ R = R := Subset.antisymm inter_subset_right (subset_inter hr.sub.1 Subset.rfl)
  have h₁ : (B ∩ R).card ≤ 1 → R.card ≤ 3 := by
    intro hh
    by_cases h : R = A
    · rw [h,ha]
    have hR : R ⊆ (A ∩ R) ∪ (B ∩ R) := by
      intro j hj
      by_cases hj' : j ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hj',hj⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hr.sub.1 hj,hj'⟩,hj⟩)
    have := (card_le_card hR).trans (card_union_le _ _)
    have := a.meet hA hr (Ne.symm h)
    omega
  unfold buy
  by_cases hd : Disjoint B R
  · rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at he h₁
    have hx : (B \ R).card = 4 := by omega
    have hm : ∀ i ∈ B, eraseBill B Q R i = (R.card:ℝ) := by
      intro i hi
      have hi' := disjoint_singleton_left.mpr (show i ∉ R from fun h => disjoint_left.mp hd hi h)
      simp [eraseBill,ask,hd.mono_left (erase_subset i B),disjoint_iff_inter_eq_empty.mp hi',hq]
    have hz : ask A B R = 0 := by simp [ask,disjoint_iff_inter_eq_empty.mp hd]
    have ht : (R.card : ℝ) ≤ 3 := by exact_mod_cast h₁ (by decide)
    rw [hz,sum_congr rfl hm,sum_const,nsmul_eq_mul,hb,hx]
    push_cast
    linarith only [ht]
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hd
  have hz : (∑ j ∈ B, eraseBill B Q R j) = eraseBill B Q R i := by
    apply sum_eq_single_of_mem i hi
    intro j _ hji
    have h : ¬Disjoint (B.erase j) R :=
      not_disjoint_iff.mpr ⟨i,mem_erase.mpr ⟨hji.symm,hi⟩,hi'⟩
    simp [eraseBill,ask,h]
  rw [hz]
  by_cases hi'' : Disjoint (B.erase i) R
  · have ht : B ∩ R = {i} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hi,hi'⟩))
      intro j hj
      exact mem_singleton.mpr (by_contra fun h =>
        disjoint_left.mp hi'' (mem_erase.mpr ⟨h,(mem_inter.mp hj).1⟩) (mem_inter.mp hj).2)
    have hx : (B \ R).card = 3 := by rw [ht,card_singleton] at he;omega
    have ht' : ({i} : Finset I) ∩ R = {i} := by simp [hi']
    have hg : (R.card : ℝ) ≤ 3 := by exact_mod_cast h₁ (by rw [ht,card_singleton])
    by_cases h : Disjoint A R
    · have hs : R ⊆ B := fun _ hj => mem_sdiff.mpr
        ⟨hr.sub.1 hj,fun h' => disjoint_left.mp h h' hj⟩
      have hh : R = {i} := (Subset.antisymm inter_subset_right (subset_inter hs Subset.rfl)).symm.trans ht
      have hm : R.card = 1 := by rw [hh,card_singleton]
      norm_num [eraseBill,ask,h,hi'',ht,hq,hx,ht',hm]
    simp only [eraseBill,ask,h,hi'',if_true,if_false,hq,ht',card_singleton,hx]
    push_cast
    linarith only [hg]
  have hu : ((B ∩ R).card:ℝ) ≤ 3 * (B \ R).card := by
    exact_mod_cast (show (B ∩ R).card ≤ 3 * (B \ R).card by omega)
  simp [eraseBill,ask,hi'']
  split <;> first | exact hu | positivity

theorem three_four (a : Seven W w f T Q) (hA : RowAt f Q A) (ha : A.card = 3) :
    RowAt f Q (Q \ A) := by
  by_contra hn
  let B := Q \ A
  have hb : B.card = 4 := by unfold B; rw [card_sdiff_of_subset hA.sub.1,a.size,ha]
  have hs : B ⊆ Q := sdiff_subset
  have aux (i) (hi : i ∈ B) : 10 ≤ bill W w f Q (fun R => eraseBill B Q R i) := by
    have hr := a.erased hA ha hn i hi
    change RowAt f Q (B.erase i) at hr
    have he : (Q \ B.erase i).card = 4 := by
      rw [card_sdiff_of_subset hr.sub.1,card_erase_of_mem hi,a.size,hb]
    have h₁ := a.units hr (show Q \ B.erase i ⊆ Q from sdiff_subset)
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)
    have h₂ := a.units hr (singleton_subset_iff.mpr (hs hi))
      (disjoint_singleton_right.mpr (notMem_erase _ _))
    have h₃ : bill W w f Q (ask (B.erase i) (Q \ B.erase i)) ≤
        bill W w f Q (ask (B.erase i) Q) :=
      a.billed fun _ _ => by
        unfold ask
        split
        · exact_mod_cast card_le_card (inter_subset_inter sdiff_subset Subset.rfl)
        exact le_rfl
    unfold eraseBill
    rw [bill_add,bill_mul]
    rw [he] at h₁
    rw [card_singleton] at h₂
    push_cast at h₁ h₂
    linarith only [h₁,h₂,h₃]
  have h := a.billed (g:=fun R => ask A B R + ∑ i ∈ B, eraseBill B Q R i)
    (h:=fun R => 3 * buy B R) (fun _ hr => a.erase_cap hA ha hn hr)
  rw [bill_add,bill_mul,bill_sum B (fun i R => eraseBill B Q R i)] at h
  have h₁ := a.units hA hs (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)
  have h₂ := sum_le_sum aux
  have h₃ := a.purchases hs
  rw [sum_const,nsmul_eq_mul] at h₂
  rw [hb] at h₁ h₂ h₃
  push_cast at h₁ h₂ h₃
  linarith only [h,h₁,h₂,h₃,a.low]

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
