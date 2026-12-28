import QuadDensity

/-!
# A full set of witnesses through a largest local trace
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

theorem Failure.dense_through (a : Failure W w f T J 5) (hn : J.card = 33)
    (ho : ∀ i, Pure H W w T (f i)) (hp : RowAt f J P) (hr : RowAt f J R)
    (hd : Disjoint P R) (hx : extra W w f J R < 3/2)
    (hq : RowAt f P Q) (hbig : 8 < P.card) (he : ∀ R, RowAt f P R → R.card ≤ Q.card) (hl : l ∈ P \ Q) (h : p ∈ Q) :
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
  have hm' := QuadDozen.eighthalf a hn hp hu (fun e => hkp (e.symm ▸ hku))
  have hm : (P ∩ U).card ≤ Q.card := by
    by_contra! hg
    exact hg.not_ge (he _ (hu.tri_trace hp.sub.1 (by omega)
      (by omega)))
  obtain ⟨v,hv⟩ := hu.witness
  obtain ⟨j,hj',hj⟩ := hu.some_out
  have hw : v ∈ W := (ho j).1 (by
    by_contra h'
    exact hj (hv ▸ mem_omissions.mpr ⟨hj',h'⟩))
  have hmem : p ∈ omissions f Q v := by
    rw [omissions_inside (hq.sub.1.trans hp.sub.1),hv]
    exact mem_inter.mpr ⟨h,hpu⟩
  have ht : RowAt f Q (omissions f Q v) := by
    refine ⟨⟨filter_subset _ _,fun h' => ?_⟩,⟨p,hmem⟩,v,rfl⟩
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
  exact ⟨_,ht,hmem,v,mem_filter.mpr ⟨hw,ht⟩,rfl,(mem_omissions.mp hlv).2⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
