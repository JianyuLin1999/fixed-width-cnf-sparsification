import SixGapBound

/-!
# Disjoint traces of which one has size at least seven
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

theorem fits (hp : a.row a.J P) (hh : a.row P H) (hn : 5 ≤ H.card) :
    P.card ≤ H.card + 8 :=
  a.fam.large_trace_size a.pos a.rank a.cost a.opt (a.focus.separated.sub hp.sub.1)
    (a.small hp) hh hn

theorem big_partner (hp : a.row a.J P) (hh : a.row P H)
    (hn : 7 ≤ H.card) (hm : H.card + 6 ≤ P.card) : a.row P (P \ H) :=
  a.fam.trace_partner a.pos a.rank a.cost a.opt (a.focus.separated.sub hp.sub.1)
    (a.small hp) hh (by omega) (by omega) (Or.inl hn)

theorem complete (hp : a.row a.J P) (hh : a.row P H) (hb : a.row P B)
    (hd : Disjoint B H) (hn : 5 ≤ H.card) (hm : 7 ≤ B.card) : B = P \ H :=
  a.partner hh hb hd (a.fam.trace_partition a.pos a.rank a.cost a.opt
    (a.focus.separated.sub hp.sub.1) (a.small hp) hh hb hd.symm hn hm)

theorem still_out (hh : a.row P H) (hb : a.row P B) (hd : Disjoint B H)
    (ht : ¬a.row P (P \ H)) : ¬P ⊆ H ∪ B := by
  intro h
  have he := a.partner hh hb hd (Subset.antisymm h (union_subset hh.sub.1 hb.sub.1))
  exact ht (he ▸ hb)

theorem unpaired_other (hp : a.row a.J P) (hh : a.row P H) (hb : a.row P B)
    (hd : Disjoint B H) (hn : 5 ≤ H.card) (ht : ¬a.row P (P \ H)) :
    ¬a.row P (P \ B) := by
  intro h
  have hs := a.sdiff_alt hb hh hd.symm
  have he : H = P \ B := by
    by_contra hn'
    have h₄ := a.meet_four (by linarith only [a.small hp]) hh h hn'
    rw [inter_eq_left.mpr hs] at h₄
    omega
  rw [he,Finset.sdiff_sdiff_eq_self hb.sub.1] at ht
  exact ht hb

/-! ## Unpaired six-traces have small price excess -/

theorem lone_small (hp : a.row a.J P) (hh : a.row P H) (hn : H.card = 6)
    (ht : ¬a.row P (P \ H)) (hb : a.row P B) (hd : Disjoint H B) : B.card ≤ 5 := by
  by_contra! h
  have g : a.Gap P H B := ⟨hp,hh,hb,hn,by omega,hd.symm,a.still_out hh hb hd.symm ht⟩
  have hm := g.not_six
  exact ht (a.complete hp hh hb hd.symm (by omega) (by omega) ▸ hb)

theorem lone_price (hp : a.row a.J P) (he : 13 ≤ P.card) (hh : a.row P H)
    (hn : H.card = 6) (ht : ¬a.row P (P \ H)) :
    P.card = 13 ∧ a.z H < 31/10 := by
  have h := a.price hh (b:=5) fun _ hb hd => a.lone_small hp hh hn ht hb hd
  rw [hn] at h
  push_cast at h
  have hz : (P.card:ℝ) < 14 := by
    linarith only [a.small hp,h,a.split hh.sub.1,a.three (P:=H) (by omega)]
  have hu : P.card < 14 := by exact_mod_cast hz
  have e : P.card = 13 := by omega
  rw [e] at h
  push_cast at h
  exact ⟨e,by linarith only [a.small hp,h,a.split hh.sub.1]⟩

theorem lone_five (hp : a.row a.J P) (he : 13 ≤ P.card) (hh : a.row P H)
    (hn : H.card = 6) (ht : ¬a.row P (P \ H)) :
    ∃ B, a.row P B ∧ B.card = 5 ∧ ¬a.row P (P \ B) := by
  by_contra! hs
  have h := a.price hh (b:=4) fun B hb hd => by
    have hm := a.lone_small hp hh hn ht hb hd
    by_contra! h'
    exact a.unpaired_other hp hh hb hd.symm (by omega) ht (hs B hb (by omega))
  rw [(a.lone_price hp he hh hn ht).1,hn] at h
  push_cast at h
  linarith only [h,a.small hp,a.split hh.sub.1,a.three (P:=H) (by omega)]

def sixes (P H : Finset I) := (a.rows P).filter fun R => R.card = 6 ∧ Disjoint H R

@[simp] theorem mem_sixes : R ∈ a.sixes P H ↔ a.row P R ∧ R.card = 6 ∧ Disjoint H R := by
  simp [sixes]

theorem few_sixes (hp : a.row a.J P) (he : P.card = 13) (hh : a.row P H)
    (hn : H.card = 5) : (a.sixes P H).card ≤ 4 := by
  have hs (R) (hr : R ∈ a.sixes P H) : R ⊆ P \ H := by
    obtain ⟨hr,_,hd⟩ := a.mem_sixes.mp hr
    exact a.sdiff_alt hh hr hd.symm
  have h (R) (hr : R ∈ a.sixes P H) : R.card = 6 := (a.mem_sixes.mp hr).2.1
  have hc : (P \ H).card = 8 := by rw [card_sdiff_of_subset hh.sub.1,he,hn]
  have ht := count_remainders hs h (balance hs h (by
    intro R hr S hs hne
    have := a.meet_four (by linarith only [a.small hp]) (a.mem_sixes.mp hr).1
      (a.mem_sixes.mp hs).1 hne
    omega))
  rw [hc] at ht
  omega

/-! ## Complementing the five- and six-traces on thirteen or more labels -/

theorem sixes_price (hp : a.row a.J P) (he : P.card = 13) (hh : a.row P H)
    (hn : H.card = 5) (ht : ¬a.row P (P \ H)) :
    ∑ R ∈ a.sixes P H, a.u P R ≤ 1/2 := by
  let D := a.sixes P H
  by_cases h : D.card ≤ 1
  · have hu (R) (hr : R ∈ D) : a.u P R ≤ 1/2 := by
      obtain ⟨hr,_,hd⟩ := a.mem_sixes.mp hr
      obtain ⟨i,hi,hi'⟩ := not_subset.mp (a.still_out hh hr hd.symm ht)
      rw [mem_union,not_or] at hi'
      linarith only [a.miss hh hr hd hi hi'.1 hi'.2,a.small hp,
        a.split hh.sub.1,a.three hn.ge]
    simpa using a.class_cap h (by norm_num : (0:ℝ) ≤ 1/2) hu
  have hu (R) (hr : R ∈ D) : a.u P R ≤ 1/10 := by
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (D.erase R).card by
      rw [card_erase_of_mem hr];omega)
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    obtain ⟨hr,hr',hd⟩ := a.mem_sixes.mp hr
    obtain ⟨hs,hs',hd'⟩ := a.mem_sixes.mp hs
    have ht' := a.unpaired_other hp hh hs hd'.symm hn.ge ht
    have g : a.Gap P S H := ⟨hp,hs,hh,hs',hn.ge,hd',a.still_out hs hh hd' ht'⟩
    have h₄ := a.meet_four (by linarith only [a.small hp]) hs hr hne
    have hx : (S ∩ R).card = 4 := by
      have hu := card_le_card (union_subset (a.sdiff_alt hh hs hd'.symm)
        (a.sdiff_alt hh hr hd.symm))
      rw [card_sdiff_of_subset hh.sub.1] at hu
      have := card_union_add_card_inter S R
      omega
    have hsr : a.row S (S ∩ R) := a.trace hr hs.sub.1 (card_pos.mp (by omega)) (fun h =>
      hne (eq_of_subset_of_card_le h (by omega)))
    have hv : a.u P R ≤ a.u S (S ∩ R) := by
      rw [a.trace_u hs.sub.1 hsr]
      exact a.inc fun _ _ h => by rw [h]
    linarith only [hv,g.light (a.mem_fours.mpr ⟨hsr,hx⟩),
      (a.lone_price hp he.ge hs hs' ht').2]
  have hm := a.class_cap (a.few_sixes hp he hh hn) (by norm_num : (0:ℝ) ≤ 1/10) hu
  push_cast at hm
  linarith only [hm]

theorem partner_five (hp : a.row a.J P) (he : 13 ≤ P.card)
    (hh : a.row P H) (hn : H.card = 5) : a.row P (P \ H) := by
  by_contra ht
  have hu := a.fits hp hh hn.ge
  have he' : P.card = 13 := by omega
  have h : (P.card:ℝ) - H.card ≤ 5 * a.x P H + ∑ R ∈ a.sixes P H, a.u P R := by
    refine (a.all_demand hh).trans ?_
    rw [a.pool hh,a.class_sum,amt,amt,a.times,a.plus]
    refine a.less fun R hr => ?_
    by_cases d : Disjoint H R
    · have h₆ : R.card ≤ 6 := by
        by_contra! hm
        exact ht (a.complete hp hh hr d.symm hn.ge hm ▸ hr)
      by_cases h' : R.card = 6
      · norm_num [d,h',hr]
      have hb : (R.card:ℝ) ≤ 5 := by exact_mod_cast (show R.card ≤ 5 by omega)
      simp [d,h',hb]
    simp [d]
  rw [he',hn] at h
  push_cast at h
  linarith only [h,a.sixes_price hp he' hh hn ht,a.small hp,a.split hh.sub.1,a.three hn.ge]

theorem partner_six (hp : a.row a.J P) (he : 13 ≤ P.card)
    (hh : a.row P H) (hn : H.card = 6) : a.row P (P \ H) := by
  by_contra ht
  obtain ⟨_,hb,hb',h⟩ := a.lone_five hp he hh hn ht
  exact h (a.partner_five hp he hb hb')

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
