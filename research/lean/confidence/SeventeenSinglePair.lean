import SeventeenSingleOmitted

/-!
# Large and small pair weights on one side of a split
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace SixChoice

private theorem single_point (a : Family W w f T) (hi : i ∈ A)
    (hp : 0 < mass w (oppositePair W f A i)) :
    1 ≤ mass w (bloc W f A {i}) := by
  obtain ⟨v,hv⟩ : (oppositePair W f A i).Nonempty := by
    by_contra! h
    rw [h,mass,sum_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  have hr := (mem_filter.mp hv).2
  rw [he] at hr
  refine (a.charge hr hi (notMem_erase _ _)).trans (a.mono ?_)
  intro u hu
  obtain ⟨hu,hv'⟩ := mem_sdiff.mp hu
  refine mem_filter.mpr ⟨(mem_core.mp hu).1,Subset.antisymm ?_
    (singleton_subset_iff.mpr (mem_omissions.mpr ⟨hi,hv'⟩))⟩
  intro j hj
  obtain ⟨hj,hn⟩ := mem_omissions.mp hj
  exact mem_singleton.mpr (by_contra fun h => hn (core_in (mem_erase.mpr ⟨h,hj⟩) hu))

/-- At least one pair weighs at most the excess over two. If all three
are heavier, each of the two other singletons costs a full unit. -/
theorem small_pair (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (he : A.card = 3) (hz : 2 ≤ left W w f T A) :
    ∃ i ∈ A, mass w (oppositePair W f A i) ≤ left W w f T A - 2 := by
  by_contra! h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have hx : (A.erase i).card = 2 := by rw [card_erase_of_mem hi,he]
  obtain ⟨j,k,hjk,hjk'⟩ := card_eq_two.mp hx
  have hj : j ∈ A.erase i := by rw [hjk'];simp
  have hk : k ∈ A.erase i := by rw [hjk'];simp
  have h₀ (l) (hl : l ∈ A.erase i) :
      1 ≤ mass w (bloc W f A {l}) ∧ bloc W f A {l} ⊆ living W f A ∩ f i ∧
      Disjoint (bloc W f A {l}) (oppositePair W f A i) := by
    obtain ⟨hne,hl⟩ := mem_erase.mp hl
    refine ⟨single_point a hl (by linarith only [hz,h l hl]),?_,?_⟩
    · intro v hv
      obtain ⟨hw,ht⟩ := mem_filter.mp hv
      have hv' : v ∈ f i := by_contra fun h' => hne (mem_singleton.mp
        (show i ∈ ({l} : Finset I) from ht ▸ mem_omissions.mpr ⟨hi,h'⟩)).symm
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hw,⟨⟨filter_subset _ _,
        fun h' => (mem_omissions.mp (h' hi)).2 hv'⟩,by rw [ht];simp,v,rfl⟩⟩,hv'⟩
    refine disjoint_left.mpr fun v hv hv' => ?_
    have hm : ({l} : Finset I) = A.erase i :=
      (mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2
    rw [←hm,card_singleton] at hx
    contradiction
  have hd : Disjoint (bloc W f A {j}) (bloc W f A {k}) := by
    refine disjoint_left.mpr fun v hv hv' => hjk ?_
    exact singleton_injective ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2)
  have hs : oppositePair W f A i ⊆ living W f A ∩ f i := by
    intro v hv
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨hv,by_contra fun h' => notMem_erase i A
      (ht ▸ mem_omissions.mpr ⟨hi,h'⟩)⟩
  obtain ⟨hj₁,hj₂,hj₃⟩ := h₀ j hj
  obtain ⟨hk₁,hk₂,hk₃⟩ := h₀ k hk
  have hu : mass w (bloc W f A {j}) + mass w (bloc W f A {k}) +
      mass w (oppositePair W f A i) ≤ left W w f T A := by
    rw [←active_left ho hi,mass,mass,mass,←sum_union hd,←sum_union (disjoint_union_left.mpr ⟨hj₃,hk₃⟩)]
    exact a.mono (union_subset (union_subset hj₂ hk₂) hs)
  linarith only [hu,hj₁,hk₁,h i hi]

/-- With a unique split, a pair on A is disjoint from B already in Q.
The missing point costs a further unit in the pool of B. -/
theorem pair_budget (a : Family W w f T) (ha : RowAt f Q A) (he : A.card = 3)
    (hb : RowAt f Q B) (hd : Disjoint A B)
    (hu : ∀ S, RowAt f Q S → 3 ≤ S.card → S = A ∨ S = B) (hi : i ∈ A) :
    mass w (oppositePair W f A i) ≤ left W w f T Q - 1 - left W w f T B := by
  have hs : oppositePair W f A i ⊆ pool W f Q B ∩ f i := by
    intro v hv
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    have hr := (mem_filter.mp (living_sub ha.sub.1 hv)).2
    have hs : A.erase i ⊆ omissions f Q v := by
      rw [←ht,omissions_inside ha.sub.1]
      exact inter_subset_right
    have hn : i ∉ omissions f Q v := by
      intro hh
      exact notMem_erase i A (ht ▸ mem_omissions.mpr ⟨hi,(mem_omissions.mp hh).2⟩)
    have hl : (A.erase i).card = 2 := by rw [card_erase_of_mem hi,he]
    have hx : A.erase i = omissions f Q v := by
      refine eq_of_subset_of_card_le hs ?_
      by_contra! h
      rcases hu _ hr (by omega) with e|e
      · exact hn (e.symm ▸ hi)
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A.erase i).card by omega)
      exact disjoint_left.mp hd (mem_of_mem_erase hj) (e ▸ hs hj)
    have hsub : omissions f Q v ⊆ A := by rw [←hx];exact erase_subset _ _
    have hh := hb.in_pool (W:=W) hr (hd.symm.mono_right hsub)
    exact mem_inter.mpr ⟨hh (mem_filter.mpr ⟨(mem_filter.mp hv).1,rfl⟩),
      by_contra fun h => hn (mem_omissions.mpr ⟨ha.sub.1 hi,h⟩)⟩
  have h₁ := a.mono hs
  have h₂ : 1 ≤ mass w (pool W f Q B \ f i) := by
    rw [pool_charge (ha.sub.1 hi)]
    exact a.charge hb (ha.sub.1 hi) (fun h => disjoint_left.mp hd hi h)
  have h₃ : mass w (pool W f Q B \ f i) + mass w (pool W f Q B ∩ f i) =
      extra W w f Q B := by
    rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
    rfl
  linarith only [h₁,h₂,h₃,left_drop (W:=W) (T:=T) (w:=w) hb (le_refl _)]

end SixChoice

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
