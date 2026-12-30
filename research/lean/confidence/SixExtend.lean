import SixPool

/-!
# What a large trace may carry outside its parent row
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

theorem inside (ha : a.row J A) (hp : P ⊆ J) (ht : A ⊂ P) : a.row P A := by
  obtain ⟨v,hv⟩ := ha.witness
  refine ⟨ht,ha.ne,v,?_⟩
  rw [omissions_inside hp,hv,inter_eq_right.mpr ht.1]

theorem trace (ha : a.row J A) (hp : P ⊆ J)
    (he : (P ∩ A).Nonempty) (hn : ¬ P ⊆ A) : a.row P (P ∩ A) :=
  ha.tri_trace hp (card_pos.mpr he)
    (card_lt_card ⟨inter_subset_left,fun h => hn (h.trans inter_subset_right)⟩)

theorem lift (hp : P ⊆ J) (hs : a.row P S) :
    ∃ R, a.row J R ∧ P ∩ R = S := by
  obtain ⟨v,hv⟩ := hs.witness
  have hr : a.row J (omissions a.f J v) := by
    obtain ⟨i,hi⟩ := hs.ne
    obtain ⟨j,hj,hj'⟩ := hs.some_out
    rw [← hv] at hi hj'
    refine ⟨⟨filter_subset _ _,fun h => hj' (mem_omissions.mpr
      ⟨hj,(mem_omissions.mp (h (hp hj))).2⟩)⟩,
      ⟨i,mem_omissions.mpr ⟨hp (mem_omissions.mp hi).1,(mem_omissions.mp hi).2⟩⟩,v,rfl⟩
  exact ⟨_,hr,(omissions_inside hp v).symm.trans hv⟩

theorem uniq (hp : a.row a.J P) (hs : a.row P S) (he : 5 ≤ S.card)
    (hx : a.row a.J X) (hy : a.row a.J Y) (hX : P ∩ X = S) (hY : P ∩ Y = S)
    (hx' : ¬ X ⊆ P) (hy' : ¬ Y ⊆ P) : X = Y := by
  have sub (A B) (ha : a.row a.J A) (hb : a.row a.J B)
      (h₁ : P ∩ A = S) (h₂ : P ∩ B = S) (h₃ : ¬ B ⊆ P) : A ⊆ B := by
    by_contra h
    have ht := a.focus.pair_cyclic hp ha hb (fun t => hs.sub.2 (h₁ ▸
      (inter_eq_left.mpr t).ge)) h h₃
    rw [h₁,inter_eq_left.mpr (show S ⊆ B from h₂ ▸ inter_subset_right)] at ht
    omega
  exact Subset.antisymm (sub X Y hx hy hX hY hy') (sub Y X hy hx hY hX hx')

theorem alternatives (hp : a.row a.J P) (hs : a.row P S) (he : 5 ≤ S.card)
    (hx : a.row a.J X) (hX : P ∩ X = S) (hx' : ¬ X ⊆ P)
    (hr : a.row a.J R) (hR : P ∩ R = S) : R = S ∨ R = X := by
  by_cases h : R ⊆ P
  · exact Or.inl ((inter_eq_right.mpr h).symm.trans hR)
  exact Or.inr (a.uniq hp hs he hr hx hR hX h hx')

theorem local_bound (hp : a.row a.J P) (hs : a.row P S)
    (hr : a.row a.J R) (hne : P ≠ R) (hb : 9 ≤ P.card)
    (ht : 5 ≤ (S ∩ R).card) : P ∩ R = S := by
  have hn : ¬ P ⊆ R := by
    intro h
    have := a.first hp hr hne
    rw [inter_eq_left.mpr h] at this
    omega
  have ht' : S ∩ R ⊆ P ∩ R := inter_subset_inter hs.sub.1 Subset.rfl
  have ha := a.trace hr hp.sub.1 ((card_pos.mp (by omega : 0 < (S ∩ R).card)).mono ht') hn
  by_contra! h
  have hh := a.meet_four (show a.z P < 5 by linarith only [a.small hp]) ha hs h
  have hm : S ∩ R ⊆ (P ∩ R) ∩ S := subset_inter ht' inter_subset_left
  have := (card_le_card hm).trans hh
  omega

/-! ## Demand at each label forces a complementary trace -/

theorem whole (hs : a.row A S)
    (hx : a.x A S * (((A \ S).card:ℝ) - 1) < (A \ S).card) :
    a.row A (A \ S) := by
  by_contra hn
  have h := a.fam.cover hs (b:=((A \ S).card:ℝ) - 1) (fun R hr hd => by
    have ht : R ⊆ A \ S :=
      fun _ h => mem_sdiff.mpr ⟨hr.sub.1 h,disjoint_left.mp hd.symm h⟩
    have hl : R.card + 1 ≤ (A \ S).card :=
      card_lt_card ⟨ht,fun h => hn (Subset.antisymm ht h ▸ hr)⟩
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hl))
  have hm : ((A \ S).card:ℝ) = A.card - (S.card:ℝ) := by
    rw [card_sdiff_of_subset hs.sub.1,Nat.cast_sub (card_le_card hs.sub.1)]
  change _ ≤ _ + a.x A S * _ at h
  linarith only [hx,hm,h]

theorem side_count (hz : a.z A < 5) (hh : a.row A H) (hb : a.row A B)
    (hd : Disjoint B H) :
    (H.card:ℝ) ≤ 4 * a.x A B + ((H.card:ℝ) - 4) * a.u A H := by
  refine (a.demand hb hh.sub.1 hd).trans ?_
  rw [a.pool hb,u,amt,amt,a.times,a.times,a.plus]
  apply a.less
  intro R hr
  by_cases he : R = H
  · subst R; simp [hd]
  have ht : ((H ∩ R).card:ℝ) ≤ 4 := by
    exact_mod_cast a.meet_four hz hh hr (Ne.symm he)
  by_cases ht' : Disjoint B R <;> simp [ht',he,ht]

theorem six_heavy (hz : a.z A < 5) (hh : a.row A H) (hb : a.row A B)
    (hd : Disjoint B H) (he : H.card = 6) :
    1 - 2 * (a.z A - a.z B - 1) ≤ a.u A H := by
  have h := a.side_count hz hh hb hd
  rw [he] at h
  push_cast at h
  linarith only [h,a.split hb.sub.1]

theorem short_other (hx : a.z X < 25/6) (hh : a.row X H)
    (he : H.card = 6) (hn : 11 ≤ X.card) (hm : X.card ≤ 12) : 2/3 < a.u X H := by
  have h : 5 ≤ (X \ H).card ∧ (X \ H).card ≤ 6 := by
    rw [card_sdiff_of_subset hh.sub.1]; omega
  have hb : a.x X H < 7/6 := by
    linarith only [a.split hh.sub.1,hx,a.three (show 5 ≤ H.card by omega)]
  have hl : (5:ℝ) ≤ (X \ H).card := by exact_mod_cast h.1
  have hu : ((X \ H).card:ℝ) ≤ 6 := by exact_mod_cast h.2
  have ht := a.whole hh (by
    linarith only [hu,mul_lt_mul_of_pos_right hb
      (show 0 < ((X \ H).card:ℝ) - 1 by linarith only [hl])])
  linarith only [hx,a.three h.1,a.six_heavy (by linarith only [hx]) hh ht
    disjoint_sdiff_self_left he]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
