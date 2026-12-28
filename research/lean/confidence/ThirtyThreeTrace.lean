import SeventeenSpectrum
import SplitTrace

/-!
# A cheap disjoint pool forces an eight-trace and simultaneous witnesses
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}

theorem Failure.thirty_trace (a : Failure W w f T J 5) (hn : J.card = 33)
    (hp : RowAt f J P) (hr : RowAt f J R) (hd : Disjoint P R) (he : 14 ≤ P.card)
    (hx : extra W w f J R < 3/2) :
    ∃ Q, RowAt f P Q ∧ Q.card = 8 := by
  have h₁ : 2 * P.card < J.card := by exact_mod_cast a.row_half hp
  have h₂ : 2 * R.card < J.card := by exact_mod_cast a.row_half hr
  obtain ⟨k,hk,hk'⟩ := not_subset.mp (show ¬ J ⊆ P ∪ R from by
    intro ht
    have := (card_le_card ht).trans (card_union_le P R)
    omega)
  have hkp : k ∉ P := fun h => hk' (mem_union_left _ h)
  have hkr : k ∉ R := fun h => hk' (mem_union_right _ h)
  obtain ⟨U,hu,_,hku,hc⟩ :
      ∃ U, RowAt f J U ∧ Disjoint R U ∧ k ∈ U ∧ 7 < (P ∩ U).card := by
    by_contra! hh
    have hh' := a.fam.trace_bound hr hp.sub.1 hd.symm hk hkr (b:=7)
      (fun u h d t => by exact_mod_cast hh u h d t)
    have h₃ : (14:ℝ) ≤ P.card := by exact_mod_cast he
    linarith only [hh',mul_lt_mul_of_pos_right hx (lt_of_lt_of_le (by norm_num) h₃),h₃]
  have hm : 4 * (P ∩ U).card < J.card := by
    exact_mod_cast a.trace_quarter hp hu (fun h => hkp (h.symm ▸ hku))
  obtain ⟨v,hv⟩ := hu.witness
  refine ⟨P ∩ U,⟨⟨inter_subset_left,fun h => ?_⟩,card_pos.mp (by omega),v,?_⟩,by omega⟩
  · have := card_le_card h
    omega
  · rw [omissions_inside hp.sub.1,hv]

/-- Any three labels outside the row occur together in a single donor. -/
theorem Family.triple_donor (a : Family W w f T) (hr : RowAt f J R)
    (hx : extra W w f J R < 3/2) (hk : k ∈ J \ R)
    (hp : p ∈ J \ R) (hl : l ∈ J \ R) (hne : p ≠ l) :
    ∃ U, RowAt f J U ∧ k ∈ U ∧ p ∈ U ∧ l ∈ U := by
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  have hs : ({p,l} : Finset I) ⊆ J \ R := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hp
    · exact hl
  have hd : Disjoint R ({p,l} : Finset I) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hs h')).2 h
  have he : ({p,l} : Finset I).card = 2 := by simp [hne]
  by_contra! hh
  have hb := a.trace_bound hr (hs.trans sdiff_subset) hd hk hk' (b:=1) (by
    intro U hu _ hku
    have hm : ¬ ({p,l} : Finset I) ⊆ U := by
      intro ht
      exact hh U hu hku (ht (by simp)) (ht (by simp))
    have hlt : ({p,l} ∩ U : Finset I).card < ({p,l} : Finset I).card :=
      card_lt_card ⟨inter_subset_left,fun h => hm (h.trans inter_subset_right)⟩
    exact_mod_cast (show ({p,l} ∩ U : Finset I).card ≤ 1 by omega))
  rw [he] at hb
  push_cast at hb
  linarith only [hx,hb]

/-- A triple including a point outside both rows produces a proper
trace through each prescribed point, marked by an external label. -/
theorem Failure.thirty_through (a : Failure W w f T J 5) (hn : J.card = 33)
    (ho : ∀ i, Pure H W w T (f i)) (hp : RowAt f J P) (hr : RowAt f J R)
    (hd : Disjoint P R) (hx : extra W w f J R < 3/2)
    (hq : RowAt f P Q) (he : Q.card = 8) (hl : l ∈ P \ Q) (h : p ∈ Q) :
    ∃ S, RowAt f Q S ∧ p ∈ S ∧ through W f Q S l := by
  have h₁ : 2 * P.card < J.card := by exact_mod_cast a.row_half hp
  have h₂ : 2 * R.card < J.card := by exact_mod_cast a.row_half hr
  obtain ⟨k,hk,hk'⟩ := not_subset.mp (show ¬ J ⊆ P ∪ R from by
    intro ht
    have := (card_le_card ht).trans (card_union_le P R)
    omega)
  have hkp : k ∉ P := fun h => hk' (mem_union_left _ h)
  have hkr : k ∉ R := fun h => hk' (mem_union_right _ h)
  obtain ⟨hl,hl'⟩ := mem_sdiff.mp hl
  have hs : P ⊆ J \ R := fun _ t => mem_sdiff.mpr ⟨hp.sub.1 t,disjoint_left.mp hd t⟩
  obtain ⟨U,hu,hku,hpu,hlu⟩ := a.fam.triple_donor hr hx (mem_sdiff.mpr ⟨hk,hkr⟩)
    (hs (hq.sub.1 h)) (hs hl) (fun e => hl' (e ▸ h))
  have hm : 4 * (P ∩ U).card < J.card := by
    exact_mod_cast a.trace_quarter hp hu (fun e => hkp (e.symm ▸ hku))
  obtain ⟨v,hv⟩ := hu.witness
  obtain ⟨j,hj',hj⟩ := hu.some_out
  have hw : v ∈ W := (ho j).1 (by
    by_contra h'
    exact hj (hv ▸ mem_omissions.mpr ⟨hj',h'⟩))
  have hm' : p ∈ omissions f Q v := by
    rw [omissions_inside (hq.sub.1.trans hp.sub.1),hv]
    exact mem_inter.mpr ⟨h,hpu⟩
  have ht : RowAt f Q (omissions f Q v) := by
    refine ⟨⟨filter_subset _ _,fun h' => ?_⟩,⟨p,hm'⟩,v,rfl⟩
    rw [omissions_inside (hq.sub.1.trans hp.sub.1),hv] at h'
    have h₃ : insert l Q ⊆ P ∩ U := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_inter.mpr ⟨hl,hlu⟩
      · exact mem_inter.mpr ⟨hq.sub.1 hi,(mem_inter.mp (h' hi)).2⟩
    have hc := card_le_card h₃
    rw [card_insert_of_notMem hl'] at hc
    omega
  have hlv : l ∈ omissions f J v := hv.symm ▸ hlu
  exact ⟨_,ht,hm',v,mem_filter.mpr ⟨hw,ht⟩,rfl,(mem_omissions.mp hlv).2⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
