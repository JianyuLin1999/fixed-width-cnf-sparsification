import SeventeenSevenTwo

/-!
# At most three four-point traces on seven labels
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
variable {D : Finset (Finset I)}

theorem hits (a : Seven W w f T Q) (ho : ∀ i, Pure H W w T (f i))
    (hd : ∀ A ∈ D, RowAt f Q A ∧ A.card = 4)
    (hr : RowAt f Q R) (he : R.card = 2) :
    (D.filter (fun A => R ⊆ A)).card ≤ 2 ∧
      (D.filter (fun A => Disjoint A R)).card ≤ 1 := by
  let E := D.filter fun A => R ⊆ A
  have ht (A) (ha : A ∈ E) : A ∈ D ∧ R ⊆ A := mem_filter.mp ha
  have hh : (E : Set (Finset I)).PairwiseDisjoint (fun A => A \ R) := by
    intro A ha B hb hn
    obtain ⟨hA,sA⟩ := ht A ha
    obtain ⟨hB,sB⟩ := ht B hb
    have hx := a.meet (hd A hA).1 (hd B hB).1 hn
    have hy := eq_of_subset_of_card_le (subset_inter sA sB) (by omega)
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2
      (hy.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp h').1⟩)
  constructor
  · have hm : (E.biUnion fun A => A \ R) ⊆ Q \ R :=
      biUnion_subset.mpr fun A ha => sdiff_subset_sdiff (hd A (ht A ha).1).1.sub.1 Subset.rfl
    have hv (A) (ha : A ∈ E) : (A \ R).card = 2 := by
      rw [card_sdiff_of_subset (ht A ha).2,(hd A (ht A ha).1).2,he]
    have := card_le_card hm
    rw [card_biUnion hh,sum_congr rfl hv,sum_const,smul_eq_mul,card_sdiff_of_subset hr.sub.1,
      a.size,he] at this
    change E.card ≤ 2
    omega
  · refine card_le_one.mpr ?_
    intro A ha B hb
    obtain ⟨hA,hA'⟩ := mem_filter.mp ha
    obtain ⟨hB,hB'⟩ := mem_filter.mp hb
    obtain ⟨p,hp⟩ := hd A hA
    obtain ⟨q,hq⟩ := hd B hB
    by_contra h
    have h₁ := a.two_meet ho p q hp hq h
    have h₂ := card_union_add_card_inter A B
    have h₃ := card_le_card (union_subset (union_subset p.sub.1 q.sub.1) hr.sub.1)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hA',hB'⟩),a.size] at h₃
    omega

def pairBill (Q A R : Finset I) :=
  5 * ask (Q \ A) A R + 10 * ask A (Q \ A) R

theorem many_cap (a : Seven W w f T Q) (ho : ∀ i, Pure H W w T (f i))
    (hd : ∀ A ∈ D, RowAt f Q A ∧ A.card = 4) (hc : D.card = 4)
    (hr : RowAt f Q R) : (∑ A ∈ D, pairBill Q A R) ≤ 8 * buy Q R := by
  have ht (A) (_hA : A ∈ D) : pairBill Q A R =
      (if R ⊆ A then 5 * (R.card:ℝ) else 0) +
      (if Disjoint A R then 10 * (R.card:ℝ) else 0) := by
    have he : Disjoint (Q \ A) R ↔ R ⊆ A := by
      refine ⟨fun h i hi => by_contra fun hn =>
        disjoint_left.mp h (mem_sdiff.mpr ⟨hr.sub.1 hi,hn⟩) hi,
        fun h => disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (h hj)⟩
    have h₁ (S) (hs : R ⊆ S) : S ∩ R = R :=
      Subset.antisymm inter_subset_right (subset_inter hs Subset.rfl)
    by_cases hs : R ⊆ A
    · have hh : ¬ Disjoint A R :=
        fun h => hr.ne.elim fun _ hi => disjoint_left.mp h (hs hi) hi
      simp [pairBill,ask,he,hs,h₁ A hs,hh]
    by_cases hs' : Disjoint A R
    · have hu : R ⊆ Q \ A := fun _ hi => mem_sdiff.mpr
        ⟨hr.sub.1 hi,fun h => disjoint_left.mp hs' h hi⟩
      simp [pairBill,ask,he,hs,hs',h₁ _ hu]
    simp [pairBill,ask,he,hs,hs']
  let X := D.filter fun A => R ⊆ A
  let Y := D.filter fun A => Disjoint A R
  have hm : X.card + Y.card ≤ 4 := by
    have h : Disjoint X Y := by
      refine disjoint_left.mpr fun A ha hb => ?_
      obtain ⟨i,hi⟩ := hr.ne
      exact disjoint_left.mp (mem_filter.mp hb).2 ((mem_filter.mp ha).2 hi) hi
    rw [←card_union_of_disjoint h,←hc]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [sum_congr rfl ht,sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,buy,card_sdiff_of_subset hr.sub.1,a.size]
  change X.card * (5 * (R.card:ℝ)) + Y.card * (10 * (R.card:ℝ)) ≤ 8 * ((7 - R.card : ℕ) : ℝ)
  suffices hs : X.card * (5 * R.card) + Y.card * (10 * R.card) ≤ 8 * (7 - R.card) by
    exact_mod_cast hs
  by_cases hh : 3 ≤ R.card
  · have h₁ (A) (ha : A ∈ X) : R = A := by
      obtain ⟨hA,hs⟩ := mem_filter.mp ha
      by_contra hn
      have ht' := a.meet hr (hd A hA).1 hn
      rw [show R ∩ A = R from Subset.antisymm inter_subset_left (subset_inter Subset.rfl hs)] at ht'
      omega
    have h₂ (A) (ha : A ∈ Y) : R = Q \ A := by
      obtain ⟨hA,hs⟩ := mem_filter.mp ha
      have hi : R ⊆ Q \ A := fun _ hv => mem_sdiff.mpr
        ⟨hr.sub.1 hv,fun hx => disjoint_left.mp hs hx hv⟩
      exact eq_of_subset_of_card_le hi (by rw [card_sdiff_of_subset (hd A hA).1.sub.1,a.size,(hd A hA).2];omega)
    have hx : X.card ≤ 1 := card_le_one.mpr fun A ha B hb => (h₁ A ha).symm.trans (h₁ B hb)
    have hy : Y.card ≤ 1 := by
      refine card_le_one.mpr fun A ha B hb => ?_
      have h := congrArg (Q \ ·) ((h₂ A ha).symm.trans (h₂ B hb))
      rwa [Finset.sdiff_sdiff_eq_self (hd A (mem_filter.mp ha).1).1.sub.1,
        Finset.sdiff_sdiff_eq_self (hd B (mem_filter.mp hb).1).1.sub.1] at h
    have hh₁ : X.card ≠ 0 → R.card = 4 := by
      intro h
      obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      rw [h₁ _ ha,(hd _ (mem_filter.mp ha).1).2]
    have hh₂ : Y.card ≠ 0 → R.card = 3 := by
      intro h
      obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      rw [h₂ _ ha,card_sdiff_of_subset (hd A (mem_filter.mp ha).1).1.sub.1,a.size,
        (hd A (mem_filter.mp ha).1).2]
    have := a.small _ hr
    interval_cases R.card <;> omega
  have h : 0 < R.card := card_pos.mpr hr.ne
  by_cases ht' : R.card = 2
  · obtain ⟨h₁,h₂⟩ := a.hits ho hd hr ht'
    change X.card ≤ 2 at h₁
    change Y.card ≤ 1 at h₂
    rw [ht'];omega
  rw [show R.card = 1 by omega];omega

theorem at_most_three (a : Seven W w f T Q) (ho : ∀ i, Pure H W w T (f i))
    (hd : ∀ A ∈ D, RowAt f Q A ∧ A.card = 4) (hc : D.card = 4) : False := by
  have hh := a.billed (g:=fun R => ∑ A ∈ D, pairBill Q A R)
    (h:=fun R => 8 * buy Q R) (fun _ hr => a.many_cap ho hd hc hr)
  rw [bill_sum D (pairBill Q),bill_mul] at hh
  have ht (A) (ha : A ∈ D) : 50 ≤ bill W w f Q (pairBill Q A) := by
    obtain ⟨hA,h⟩ := hd A ha
    have hs : Disjoint A (Q \ A) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have h₁ := a.units hA sdiff_subset hs
    have h₂ := a.units (a.four_three hA h) hA.sub.1 hs.symm
    rw [card_sdiff_of_subset hA.sub.1,a.size,h] at h₁
    rw [h] at h₂
    norm_num at h₁ h₂
    unfold pairBill
    rw [bill_add,bill_mul,bill_mul]
    linarith only [h₁,h₂]
  have h := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,hc] at h
  have hx := a.purchases (Subset.rfl : Q ⊆ Q)
  rw [a.size] at hx
  push_cast at hx h
  linarith only [hx,h,hh,a.low]

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
