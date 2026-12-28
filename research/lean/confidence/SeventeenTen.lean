import SeventeenRows

/-!
# A common point of seven-element rows inside ten labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem seven_common {L : Finset I} (hc : L.card = 10) (D : Finset (Finset I))
    (hs : ∀ R ∈ D, R ⊆ L ∧ R.card = 7)
    (hp : ∀ R ∈ D, ∀ S ∈ D, R ≠ S → (R ∩ S).card ≤ 4) :
    ∃ j ∈ L, ∀ R ∈ D, j ∈ R := by
  have hd : (D : Set (Finset I)).PairwiseDisjoint (fun R => L \ R) := by
    intro R hR S hS he
    obtain ⟨hr,hr'⟩ := hs R hR
    obtain ⟨ht,ht'⟩ := hs S hS
    have hv := hp R hR S hS he
    have hu := card_union_add_card_inter R S
    have hw : R ∪ S = L := eq_of_subset_of_card_le (union_subset hr ht) (by omega)
    refine disjoint_left.mpr fun i hi hi' => ?_
    have h : i ∈ R ∪ S := hw.symm ▸ (mem_sdiff.mp hi).1
    exact (mem_union.mp h).elim (mem_sdiff.mp hi).2 (mem_sdiff.mp hi').2
  let M := D.biUnion fun R => L \ R
  have hw : M.card = D.card * 3 := by
    unfold M
    rw [card_biUnion hd]
    have h (R) (hr : R ∈ D) : (L \ R).card = 3 := by
      rw [card_sdiff_of_subset (hs R hr).1,hc,(hs R hr).2]
    rw [sum_congr rfl h,sum_const,smul_eq_mul]
  have hu : ¬ L ⊆ M := by
    intro h
    have he : M = L := Subset.antisymm (biUnion_subset.mpr fun _ _ => sdiff_subset) h
    rw [he,hc] at hw
    omega
  obtain ⟨j,hj,hh⟩ := not_subset.mp hu
  exact ⟨j,hj,fun R hr => by_contra fun ht =>
    hh (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨hj,ht⟩⟩)⟩

theorem Failure.cost_seven (a : Failure W w f T J m) (hn : J.card = 17)
    (hp : RowAt f J P) (he : P.card = 7)
    (hm : ∀ R, RowAt f J R → R.card ≤ 7) :
    3/2 ≤ extra W w f J P := by
  let L := J \ P
  have hL : L.card = 10 := by rw [show L = J \ P from rfl,card_sdiff_of_subset hp.sub.1,hn,he]
  let D := (L.powersetCard 7).filter (RowAt f J)
  have hu (R) (hr : R ∈ D) : R ⊆ L ∧ R.card = 7 :=
    mem_powersetCard.mp (mem_filter.mp hr).1
  obtain ⟨j,hj,hj'⟩ := seven_common hL D hu (fun R hr S hs =>
    a.four_inter hn (mem_filter.mp hr).2 (mem_filter.mp hs).2)
  have hi (R) (hr : RowAt f J R) (hd : Disjoint P R) : ((L.erase j) ∩ R).card ≤ 6 := by
    have h₁ : R ⊆ L := fun i hi => mem_sdiff.mpr ⟨hr.sub.1 hi,fun h => disjoint_left.mp hd h hi⟩
    have ht : (L.erase j) ∩ R ⊆ R := inter_subset_right
    by_cases hc : R.card = 7
    · have hx := hj' R (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h₁,hc⟩,hr⟩)
      have := card_lt_card (show (L.erase j) ∩ R ⊂ R from
        ⟨ht,fun h => (mem_erase.mp (mem_inter.mp (h hx)).1).1 rfl⟩)
      omega
    have := hm R hr
    exact (card_le_card ht).trans (by omega)
  have hh := a.fam.row_test hp ((erase_subset j L).trans sdiff_subset)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_of_mem_erase h')).2 h) hi
  rw [card_erase_of_mem hj,hL] at hh
  norm_num at hh
  linarith only [hh]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
