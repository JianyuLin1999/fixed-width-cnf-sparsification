import SeventeenSevenBill

/-!
# Charging ordered differences and bounding intersections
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

theorem differences (a : Seven W w f T Q) (ho : ∀ i, Pure H W w T (f i)) (hs : B ⊆ Q) :
    B.card * ((B.card:ℝ) - 1) ≤ bill W w f Q (diff B) := by
  calc
    _ = ∑ _i ∈ B, ((B.card:ℝ) - 1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ B, ∑ j ∈ B, mass w (((living W f Q) ∩ f i) \ f j) := by
      refine sum_le_sum fun i hi => ?_
      have h : ∑ j ∈ B.erase i, (1:ℝ) ≤
          ∑ j ∈ B.erase i, mass w (((living W f Q) ∩ f i) \ f j) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        refine (a.sep i (hs hi) j (hs hj) hne.symm).le.trans (a.fam.mono ?_)
        intro v hv
        obtain ⟨hvi,hvj⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨(ho i).1 hvi,⟨filter_subset _ _,
          fun ht => (mem_omissions.mp (ht (hs hi))).2 hvi⟩,
          ⟨j,mem_omissions.mpr ⟨hs hj,hvj⟩⟩,v,rfl⟩,hvi⟩,hvj⟩
      rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hi,
        Nat.cast_sub (show 1 ≤ B.card from card_pos.mpr ⟨i,hi⟩),Nat.cast_one] at h
      exact h.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
        sum_nonneg fun v _ => a.fam.pos v)
    _ = _ := by
      simp_rw [incidences hs]
      have he (i : I) : (living W f Q) ∩ f i = (living W f Q).filter fun v => v ∈ f i :=
        by ext; simp
      simp_rw [he,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have hf : B.filter (fun i => v ∈ f i) = B \ omissions f Q v := by
        ext i
        by_cases hi : i ∈ B
        · simp [hi,mem_omissions,hs hi]
        simp [hi]
      rw [←sum_filter,hf,sum_const,nsmul_eq_mul,diff]
      ring

theorem cheap (a : Seven W w f T Q) (hr : RowAt f Q R) (he : 3 ≤ R.card) :
    extra W w f Q R < 3/2 := by
  linarith only [a.low,a.three _ hr.sub.1 he,left_drop (T:=T) (W:=W) (w:=w) hr (le_refl _)]

theorem nested (a : Seven W w f T Q) (hr : RowAt f Q R) (hs : RowAt f Q S)
    (hh : (R ∩ S).card < R.card) : (R ∩ S).card ≤ 2 := by
  by_contra! hn
  have ht := hs.tri_trace hr.sub.1 (by omega) hh
  linarith only [a.fam.price_drop ht,a.fam.price_drop hr,a.low,
    a.three _ (ht.sub.1.trans hr.sub.1) hn]

theorem meet (a : Seven W w f T Q) (hr : RowAt f Q R) (hs : RowAt f Q S)
    (hne : R ≠ S) : (R ∩ S).card ≤ 2 := by
  by_cases h : R ⊆ S
  · rw [inter_comm]
    exact a.nested hs hr (card_lt_card ⟨inter_subset_left,fun t =>
      hne (Subset.antisymm h (t.trans inter_subset_right))⟩)
  exact a.nested hr hs (card_lt_card ⟨inter_subset_left,fun t => h (t.trans inter_subset_right)⟩)

theorem four_three (a : Seven W w f T Q) (hr : RowAt f Q R) (he : R.card = 4) :
    RowAt f Q (Q \ R) := by
  by_contra hh
  have h := a.fam.cover hr (b:=2) (by
    intro U hU hd
    have ht : U ⊆ Q \ R := fun _ hi => mem_sdiff.mpr
      ⟨hU.sub.1 hi,fun h => disjoint_left.mp hd h hi⟩
    have h₁ := card_lt_card (show U ⊂ Q \ R from
      ⟨ht,fun h => hh ((Subset.antisymm ht h) ▸ hU)⟩)
    rw [card_sdiff_of_subset hr.sub.1,a.size,he] at h₁
    exact_mod_cast (show U.card ≤ 2 by omega))
  rw [a.size,he] at h
  norm_num at h
  linarith only [h,a.cheap hr (by omega)]

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
