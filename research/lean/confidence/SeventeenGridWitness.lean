import SeventeenGridBudget

/-!
# Rows through a fixed outside label exclude potential donors
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace GridPair
variable {β : ℝ}

/-- Independence of the left triple is used pointwise, including on
the rows through an outside label. -/
theorem left_unique (hw : ∀ v, 0 < w v)
    (hz : ∀ i ∈ A, ∀ j ∈ A, link w U f i j = 0) (v) (hv : v ∈ U)
    (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hvi : v ∉ f i) (hvj : v ∉ f j) : i = j := by
  by_contra hn
  have he := hz i hi j hj
  rw [link,if_neg hn] at he
  have h : 0 < mass w ((U \ f i) \ f j) :=
    sum_pos (fun x _ => hw x) ⟨v,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,hvi⟩,hvj⟩⟩
  exact h.ne he.symm

/-- The extra incidence at i through k, excluding j, uses slack in
the pair ij whenever some row through k and j misses i. -/
theorem witness (h : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) (hs : Q ⊆ J) (hk : k ∈ J)
    (hb : mass w (living W f Q \ f i) = β)
    (hx : ∃ v ∈ living W f Q \ f k, v ∉ f j ∧ v ∈ f i) :
    mass w ((living W f Q \ f k) \ f i) + link w (living W f Q) f i j ≤
      β - 1 + link w (living W f Q \ f k) f i j := by
  obtain ⟨v,hv,hj',hi'⟩ := hx
  let R := omissions f J v
  have hm : j ∈ R := mem_omissions.mpr ⟨hs hj,hj'⟩
  have hn : k ∈ R := mem_omissions.mpr ⟨hk,(mem_sdiff.mp hv).2⟩
  let U := living W f Q \ f i
  let Y := (living W f Q \ f k) \ f i
  let X := core W f R \ f i
  have hu : 1 ≤ mass w X := h.unit J i (hs hi) v hi' ⟨j,hm⟩
  have he : Disjoint (U \ f j) (Y ∩ f j) :=
    disjoint_left.mpr fun _ ht hh => (mem_sdiff.mp ht).2 (mem_inter.mp hh).2
  have hd : Disjoint ((U \ f j) ∪ (Y ∩ f j)) X := by
    refine disjoint_left.mpr fun x hx h' => ?_
    have hc := (mem_sdiff.mp h').1
    rcases mem_union.mp hx with ha|ha
    · exact (mem_sdiff.mp ha).2 (core_in hm hc)
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp ha).1).1).2 (core_in hn hc)
  have hs' : Y ⊆ U := sdiff_subset_sdiff sdiff_subset Subset.rfl
  have ht : X ⊆ U := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨trace_sub ho hj hi (mem_sdiff.mpr ⟨core_in hm hx,hx'⟩),hx'⟩
  have hh : mass w (U \ f j) + mass w (Y ∩ f j) + mass w X ≤ β := by
    rw [←hb,mass,mass,mass,←sum_union he,←sum_union hd]
    exact h.mono (union_subset (union_subset sdiff_subset (inter_subset_left.trans hs')) ht)
  have hy : mass w (Y \ f j) + mass w (Y ∩ f j) = mass w Y := by
    unfold mass
    rw [←sum_union (show Disjoint (Y \ f j) (Y ∩ f j) from
      disjoint_sdiff_self_right.symm.mono_right inter_subset_right),sdiff_union_inter]
  rw [link,link,if_neg hij,if_neg hij]
  change mass w Y + mass w (U \ f j) ≤ β - 1 + mass w (Y \ f j)
  linarith only [hu,hh,hy]

/-- A right label admits a witness avoiding at least one of any two
distinct left labels. Consequently at most one left label can have
fewer than two usable right labels. -/
theorem two_good (hw : ∀ v, 0 < w v) (hu : Y ⊆ U)
    (hz : ∀ i ∈ A, ∀ j ∈ A, link w U f i j = 0)
    (ha : A.card = 3) (hb : B.card = 3) (hy : ∀ j ∈ B, ∃ v ∈ Y, v ∉ f j) :
    ∃ i ∈ A, ∀ l ∈ A.erase i,
      1 < (B.filter fun j => ∃ v ∈ Y, v ∉ f j ∧ v ∈ f l).card := by
  let F := fun l => B.filter fun j => ∃ v ∈ Y, v ∉ f j ∧ v ∈ f l
  by_cases he : ∃ i ∈ A, (F i).card ≤ 1
  · obtain ⟨i,hi,h⟩ := he
    refine ⟨i,hi,fun l hl => ?_⟩
    obtain ⟨hne,hl⟩ := mem_erase.mp hl
    have hs : B ⊆ F i ∪ F l := by
      intro j hj
      obtain ⟨v,hv,hj'⟩ := hy j hj
      by_cases hm : v ∈ f i
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,v,hv,hj',hm⟩)
      have ht : v ∈ f l := by_contra fun h' =>
        hne (left_unique hw hz v (hu hv) l hl i hi h' hm)
      exact mem_union_right _ (mem_filter.mpr ⟨hj,v,hv,hj',ht⟩)
    have := (card_le_card hs).trans (card_union_le (F i) (F l))
    change 1 < (F l).card
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  exact ⟨i,hi,fun l hl => lt_of_not_ge fun h => he ⟨l,mem_of_mem_erase hl,h⟩⟩

end GridPair

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
