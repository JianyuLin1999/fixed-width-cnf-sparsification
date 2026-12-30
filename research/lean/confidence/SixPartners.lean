import SixLocalLift
import SixFive

/-!
# Forcing all five exterior labels into one trace
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

theorem repair_eight (hp : a.row a.J P) (ht : 13 ≤ P.card)
    (hh : a.row P H) (he : H.card = 8) (ha : a.row P A) (hn : 7 ≤ A.card)
    (hm : (A ∩ H).card = 4) : a.row P (P \ H) := by
  have hf : a.row A (A ∩ H) := a.trace hh ha.sub.1 (card_pos.mp (by omega)) (by
    intro h
    rw [inter_eq_left.mpr h] at hm
    omega)
  have hw := a.local_sample hp ha hn hf hm
  rw [show A \ (A ∩ H) = A \ H by ext; simp] at hw
  obtain ⟨hc,D,hd,m,hm',hc',hs⟩ := hw
  have ht' : 3 ≤ (A \ H).card := by
    rw [card_sdiff,inter_comm H A,hm]
    omega
  have hd' : D ⊆ P \ H := hd.trans (sdiff_subset_sdiff ha.sub.1 Subset.rfl)
  have hD := hd.trans (sdiff_subset : A \ H ⊆ A)
  have lift (i) (hi : i ∈ P \ H) :
      ∃ R, a.row P R ∧ Disjoint H R ∧ i ∈ R ∧ A ∩ R = A \ H := by
    obtain ⟨R,hr,hr',hi',hl⟩ := a.hit_half hh (a.large_cheap hp hh (by omega))
      hi hd' hm' hc'
    have t : A ∩ R ⊆ A \ H := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      exact mem_sdiff.mpr ⟨h₁,disjoint_left.mp hr'.symm h₂⟩
    have hu : (A ∩ R).Nonempty := (card_pos.mp
      (show 0 < (D ∩ R).card by omega)).mono (inter_subset_inter hD Subset.rfl)
    have hn' : ¬A ⊆ R := fun h => hc.sub.2 (Subset.trans (inter_eq_left.mpr h).ge t)
    refine ⟨R,hr,hr',hi',Subset.antisymm t (hs _ (a.trace hr ha.sub.1 hu hn') t ?_)⟩
    rw [← inter_assoc,inter_eq_left.mpr hD]
    exact hl
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬P ⊆ H ∪ A from fun h => by
    have := card_le_card h
    have := card_union_add_card_inter H A
    have := a.second hp ha
    rw [inter_comm] at hm;omega)
  rw [mem_union,not_or] at hj'
  obtain ⟨X,hx,hdx,hjx,hX⟩ := lift j (mem_sdiff.mpr ⟨hj,hj'.1⟩)
  have e : X = P \ H := by
    refine Subset.antisymm (a.sdiff_alt hh hx hdx.symm) fun i hi => ?_
    by_cases h : i ∈ A
    · have h' : i ∈ A \ H := mem_sdiff.mpr ⟨h,(mem_sdiff.mp hi).2⟩
      rw [← hX] at h'
      exact (mem_inter.mp h').2
    obtain ⟨R,hr,_,hir,hR⟩ := lift i hi
    exact a.local_uniq hp ha hc ht' hr hx hR hX (fun t => h (t hir))
      (fun t => hj'.2 (t hjx)) ▸ hir
  exact e ▸ hx

/-! ## Complementary pairs on thirteen to fifteen points -/

theorem cut_other (hs : H ⊆ P) (A : Finset I) :
    H ∩ (P \ A) = H \ (H ∩ A) := by
  ext i
  by_cases h : i ∈ H <;> simp [h]
  exact fun _ => hs h

theorem small_partner (hp : a.row a.J P) (he : 13 ≤ P.card) (ha : a.row P A)
    (hn : 5 ≤ A.card) (ht : A.card ≤ 6) : a.row P (P \ A) := by
  rcases show A.card = 5 ∨ A.card = 6 by omega with e|e
  · exact a.partner_five hp he ha e
  exact a.partner_six hp he ha e

theorem partner_eight (hp : a.row a.J P) (he : P.card = 13)
    (hh : a.row P H) (hn : H.card = 8) : a.row P (P \ H) := by
  have b := a.oct (hh.sub.1.trans hp.sub.1) hn (a.below_seven hp hh)
  obtain ⟨D,hd,hs,ht⟩ := b.pairs
  obtain ⟨F,hF⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨hf,hf'⟩ := hs F hF
  obtain ⟨hg,hg'⟩ := hs _ (ht F hF)
  have hu := a.fam.quad_small a.pos a.rank a.cost a.opt
    (a.focus.separated.sub hp.sub.1) he (a.small hp) hh hn
  have ne : F ≠ H \ F := by
    obtain ⟨i,hi⟩ := hf.ne
    exact fun h => (mem_sdiff.mp (h ▸ hi : i ∈ H \ F)).2 hi
  obtain ⟨C,hc,j,hj,v,hv,hc',hj'⟩ := b.corner_extended hu hh hf hf' hg hg' ne
  let R := omissions a.f P v
  have hr : a.row P R := (mem_filter.mp (living_sub hh.sub.1 hv)).2
  have hR : H ∩ R = C := (omissions_inside hh.sub.1 v).symm.trans hc'
  have e : C.card = 4 := hc.elim (fun h => h ▸ hf') (fun h => h ▸ hg')
  have h₅ : 5 ≤ R.card := by
    have h : C ⊂ R := by
      refine ⟨hR ▸ inter_subset_right,fun t => ?_⟩
      have ht := t (mem_omissions.mpr ⟨(mem_sdiff.mp hj).1,hj'⟩)
      exact (mem_sdiff.mp hj).2 (mem_inter.mp (hR.symm ▸ ht : j ∈ H ∩ R)).1
    have := card_lt_card h
    omega
  by_cases h₇ : 7 ≤ R.card
  · exact a.repair_eight hp he.ge hh hn hr h₇ (by rw [inter_comm,hR,e])
  have hb := a.small_partner hp he.ge hr h₅ (by omega)
  apply a.repair_eight hp he.ge hh hn hb (by rw [card_sdiff_of_subset hr.sub.1,he];omega)
  rw [inter_comm,cut_other hh.sub.1,hR,card_sdiff_of_subset (hR ▸ inter_subset_left),hn,e]

theorem partners (hp : a.row a.J P) (he : 13 ≤ P.card) (hh : a.row P H)
    (hn : 5 ≤ H.card) : a.row P (P \ H) := by
  by_cases ht : H.card ≤ 6
  · exact a.small_partner hp he hh hn ht
  by_cases hl : H.card + 6 ≤ P.card
  · exact a.big_partner hp hh (by omega) hl
  have := a.second hp hh
  exact a.partner_eight hp (by omega) hh (by omega)

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
