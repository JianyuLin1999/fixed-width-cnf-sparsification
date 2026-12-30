import SixPeak

/-!
# Two complementary triples force large omitted weight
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

theorem entries_on (hc : C ⊆ H) :
    (C.card:ℝ) * a.β H = a.bill H (fun R => ((C ∩ R).card:ℝ)) := by
  calc
    _ = ∑ _i ∈ C, a.β H := by simp
    _ = ∑ i ∈ C, mass a.w (living a.W a.f H \ a.f i) := by
      refine sum_congr rfl fun i hi => ?_
      exact sub_eq_iff_eq_add.mpr (joint_omitted a.opt (hc hi)).symm
    _ = _ := incidences hc

theorem extra_entries (hc : a.row H C) (he : a.row H E) (hd : Disjoint E C) :
    (C.card:ℝ) + (a.β H + a.z H) ≤
      a.x H E + a.x H C + C.card * a.β H := by
  refine (add_le_add (a.demand he hc.sub.1 hd) (le_refl _)).trans ?_
  rw [a.total,a.entries_on hc.sub.1,a.pool he,a.pool hc,amt,amt,a.plus,a.plus,a.plus]
  refine a.less fun R _ => ?_
  by_cases h : Disjoint C R
  · simp [h,disjoint_iff_inter_eq_empty.mp h,mark_nn]
  have ht := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  have h' : (1:ℝ) ≤ (C ∩ R).card := by exact_mod_cast ht
  by_cases d : Disjoint E R
  · simp [d,h,add_comm]
  simp [d,h,h']

theorem triple_opposite (hh : H ⊆ a.J) (hz : a.z H < 7/2)
    (hn : H.card = 6) (hc : a.row H C) (he : C.card = 3) : a.row H (H \ C) := by
  apply a.whole hc
  rw [card_sdiff_of_subset hc.sub.1,hn,he]
  norm_num
  linarith only [a.split hc.sub.1,a.two (hc.sub.1.trans hh) he.ge,hz]

theorem triple_omitted (hh : H ⊆ a.J) (hz : a.z H < 7/2)
    (hn : H.card = 6) (hc : a.row H C) (he : C.card = 3) :
    5 ≤ a.β H + a.z H := by
  have hd := a.triple_opposite hh hz hn hc he
  have h₃ : 3 ≤ (H \ C).card := by rw [card_sdiff_of_subset hc.sub.1,hn,he]
  have h := a.extra_entries hc hd disjoint_sdiff_self_left
  rw [he] at h
  push_cast at h
  linarith only [h,a.split hc.sub.1,a.split hd.sub.1,a.two (hc.sub.1.trans hh) he.ge,
    a.two (hd.sub.1.trans hh) h₃,a.strict hh hn.ge]

/-! ## Counting disjoint complements of large traces -/

theorem balance {D : Finset (Finset I)} (hs : ∀ A ∈ D, A ⊆ P) {m : ℕ}
    (he : ∀ A ∈ D, A.card = m)
    (ht : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card + P.card ≤ m + m) :
    (D : Set (Finset I)).PairwiseDisjoint (fun A => P \ A) := by
  intro A ha B hb hne
  have hu : A ∪ B = P := by
    refine eq_of_subset_of_card_le (union_subset (hs _ ha) (hs _ hb)) ?_
    have := card_union_add_card_inter A B
    have := ht A ha B hb hne
    have := he A ha
    have := he B hb
    omega
  refine disjoint_left.mpr fun i hi hj => ?_
  have h : i ∈ A ∪ B := hu.symm ▸ (mem_sdiff.mp hi).1
  exact (mem_union.mp h).elim (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2

theorem count_remainders {D : Finset (Finset I)} (hs : ∀ A ∈ D, A ⊆ P) {m : ℕ}
    (he : ∀ A ∈ D, A.card = m)
    (hd : (D : Set (Finset I)).PairwiseDisjoint (fun A => P \ A)) :
    D.card * (P.card - m) ≤ P.card := by
  have h : D.biUnion (fun A => P \ A) ⊆ P :=
    biUnion_subset.mpr fun _ _ => sdiff_subset
  have ht := card_le_card h
  rw [card_biUnion hd] at ht
  convert ht using 1
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun A ha => by rw [card_sdiff_of_subset (hs A ha),he A ha]

def fours (H : Finset I) := (a.rows H).filter fun R => R.card = 4

@[simp] theorem mem_fours : R ∈ a.fours H ↔ a.row H R ∧ R.card = 4 := by
  simp [fours]

theorem four_remainders (hh : H ⊆ a.J) (hz : a.z H < 7/2) (he : H.card = 6) :
    ((a.fours H) : Set (Finset I)).PairwiseDisjoint (fun A => H \ A) := by
  refine balance (m:=4) (fun _ h => (a.mem_fours.mp h).1.sub.1)
    (fun _ h => (a.mem_fours.mp h).2) ?_
  intro A ha B hb hn
  have := a.meet_two hh (by linarith only [hz]) (a.mem_fours.mp ha).1
    (a.mem_fours.mp hb).1 hn
  omega

theorem three_fours (hh : H ⊆ a.J) (hz : a.z H < 7/2) (he : H.card = 6) :
    (a.fours H).card ≤ 3 := by
  have h := count_remainders (m:=4) (fun _ h => (a.mem_fours.mp h).1.sub.1)
    (fun _ h => (a.mem_fours.mp h).2) (a.four_remainders hh hz he)
  rw [he] at h
  omega

/-! ## The omitted weight on a side of six containing a triple or a four -/

def sparse (H : Finset I) : Prop := ∀ A, a.row H A → A.card ≤ 2

theorem cap_four (hh : H ⊆ a.J) (hz : a.z H < 13/4) (ha : A ∈ a.fours H) :
    a.u H A < a.β H + a.z H - 5 := by
  obtain ⟨hr,he⟩ := a.mem_fours.mp ha
  have hs : a.Square A :=
    ⟨hr.sub.1.trans hh,he,by linarith only [a.drop hr,hz]⟩
  linarith only [a.beta_lower hr,a.four_weight hs,a.drop hr]

theorem four_total (hh : H ⊆ a.J) (hz : a.z H < 13/4) (he : H.card = 6)
    (hs : ¬a.sparse H) : a.amt H (fun S => S.card = 4) ≤ 3 * (a.β H + a.z H - 5) := by
  have hz' : a.z H < 7/2 := by linarith only [hz]
  have hb : 0 ≤ a.β H + a.z H - 5 := by
    unfold sparse at hs
    push Not at hs
    obtain ⟨S,ht,hm⟩ := hs
    have hu := a.fam.four_below_three (show a.z S < 3 by linarith only [a.drop ht,hz])
    rcases show S.card = 3 ∨ S.card = 4 by omega with e|e
    · exact sub_nonneg.mpr (a.triple_omitted hh hz' he ht e)
    exact (a.un H S).trans (a.cap_four hh hz (a.mem_fours.mpr ⟨ht,e⟩)).le
  have h := a.class_cap (a.three_fours hh hz' he) hb
    (fun _ h => (a.cap_four hh hz h).le)
  push_cast at h
  rw [a.class_sum] at h
  refine le_trans ?_ h
  apply a.inc
  exact fun _ hr hc => a.mem_fours.mpr ⟨hr,hc⟩

theorem six_demand (hz : a.z P < 5) (hh : a.row P H) (he : H.card = 6)
    (hb : a.row P B) (hd : Disjoint B H) :
    6 ≤ 3 * a.x P B + 3 * a.u P H + a.amt H (fun S => S.card = 4) := by
  have h := a.demand hb hh.sub.1 hd
  rw [he] at h
  push_cast at h
  refine h.trans ?_
  rw [a.pool hb,u,amt,amt,amt,a.lift_bill hh.sub.1 _ (by simp) (by simp [he]),
    a.times,a.times,a.plus,a.plus]
  refine a.less fun R hr => ?_
  by_cases d : Disjoint B R
  · by_cases e : R = H
    · subst R; norm_num [d,he]
    have ht := a.meet_four hz hh hr (Ne.symm e)
    by_cases t : (H ∩ R).card = 4
    · norm_num [d,e,t]
    have hu : ((H ∩ R).card:ℝ) ≤ 3 := by
      exact_mod_cast (show (H ∩ R).card ≤ 3 by omega)
    simpa [d,e,t] using hu
  simp [d,mark_nn,add_nonneg]

theorem rich_six (hp : P ⊆ a.J) (hz : a.z P < 17/4)
    (hh : a.row P H) (he : H.card = 6) (hb : a.row P B) (hd : Disjoint B H)
    (hs : ¬a.sparse H) : 7 + a.z B - a.z H ≤ a.β P + a.z P := by
  have hz' : a.z P < 5 := by linarith only [hz]
  linarith only [a.six_demand hz' hh he hb hd,
    a.four_total (hh.sub.1.trans hp) (by linarith only [hz,a.drop hh]) he hs,
    a.split hb.sub.1,a.beta_lower hh]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
