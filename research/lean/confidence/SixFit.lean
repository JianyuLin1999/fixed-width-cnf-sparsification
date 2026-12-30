import SixSeven

/-!
# Half measures on seven and eight labels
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

def half (P H : Finset I) : Prop :=
  ∀ B, a.row P B → Disjoint B H → 2 ≤ a.x P B + a.u P H

theorem half_seven (hp : P ⊆ a.J) (hz : a.z P < 9/2) (hh : a.row P H)
    (he : H.card = 7) : a.half P H := by
  obtain ⟨E,hE,he',hs⟩ := a.fam.quad_seven_special a.opt
    (a.focus.separated.sub (hh.sub.1.trans hp)) he
      (by change a.z H < _; linarith only [a.drop hh,hz])
  intro B hb hd
  have h : (H.card:ℝ) + E.card ≤ 5 * a.x P B + 5 * a.u P H := by
    refine (add_le_add (a.demand hb hh.sub.1 hd)
      (a.demand hb (hE.trans hh.sub.1) (hd.mono_right hE))).trans ?_
    rw [a.pool hb,u,amt,amt,a.times,a.times,a.plus,a.plus]
    apply a.less
    intro R hr
    by_cases d : Disjoint B R
    · by_cases e : R = H
      · subst R; simp [hd,inter_eq_left.mpr hE,he,he']; norm_num
      have b : (H ∩ R).card + (E ∩ R).card ≤ 5 := by
        have heq : E ∩ (H ∩ R) = E ∩ R := by rw [← inter_assoc,inter_eq_left.mpr hE]
        by_cases hn : (H ∩ R).Nonempty
        · rw [← heq]
          apply hs
          refine a.trace hr hh.sub.1 hn fun h => ?_
          have hm := a.meet_four (by linarith only [hz]) hh hr (Ne.symm e)
          rw [inter_eq_left.mpr h,he] at hm
          omega
        rw [not_nonempty_iff_eq_empty.mp hn] at heq ⊢
        rw [← heq,inter_empty,card_empty]; decide
      simp [d,e]
      exact_mod_cast b
    simp [d,mark_nn]
  rw [he,he'] at h
  push_cast at h
  linarith only [h]

theorem half_eight (hz : a.z P < 5) (hh : a.row P H) (he : H.card = 8) :
    a.half P H := by
  intro B hb hd
  have h := a.side_count hz hh hb hd
  rw [he] at h
  push_cast at h
  linarith only [h]

theorem large_side (hp : P ⊆ a.J) (hz : a.z P < 9/2) (hh : a.row P H)
    (he : 7 ≤ H.card) :
    a.half P H ∧ 6 ≤ a.β H + a.z H := by
  have h : a.z H < 7/2 := by linarith only [hz,a.drop hh]
  have ht : H.card ≤ 8 := by
    by_contra! hm
    linarith only [h,a.four hm]
  rcases show H.card = 7 ∨ H.card = 8 by omega with e|e
  · exact ⟨a.half_seven hp hz hh e,a.seven_weight (hh.sub.1.trans hp) e h⟩
  exact ⟨a.half_eight (by linarith only [hz]) hh e,a.eight_weight (hh.sub.1.trans hp) e h⟩

/-! ## Exterior labels of a large trace on twelve points -/

theorem sdiff_alt (_hh : a.row A H) (hb : a.row A B) (hd : Disjoint B H) :
    B ⊆ A \ H :=
  fun _ h => mem_sdiff.mpr ⟨hb.sub.1 h,disjoint_left.mp hd h⟩

theorem partner (hh : a.row A H) (hb : a.row A B) (hd : Disjoint B H)
    (he : A = H ∪ B) : B = A \ H := by
  refine Subset.antisymm (a.sdiff_alt hh hb hd) fun i hi => ?_
  have h := mem_sdiff.mp hi
  exact (mem_union.mp (he ▸ h.1)).resolve_left h.2

theorem fill (hp : a.row a.J P) (hz : a.z P < 17/4) (hh : a.row P H)
    (hb : a.row P B) (hd : Disjoint B H) (he : 5 ≤ H.card) (hb' : 6 ≤ B.card) :
    P = H ∪ B := by
  by_cases hn : 7 ≤ B.card
  · exact a.fam.trace_partition a.pos a.rank a.cost a.opt (a.focus.separated.sub hp.sub.1)
      (a.small hp) hh hb hd.symm he hn
  have hc : B.card = 6 := by omega
  by_contra he'
  obtain ⟨k,hk,hk'⟩ := not_subset.mp (show ¬ P ⊆ H ∪ B from
    fun h => he' (Subset.antisymm h (union_subset hh.sub.1 hb.sub.1)))
  have hkp : k ∉ H := fun h => hk' (mem_union_left _ h)
  have hkb : k ∉ B := fun h => hk' (mem_union_right _ h)
  have h := QuadDozen.bill a.fam hh (a.sdiff_alt hh hb hd)
    (empty_subset _) (mem_sdiff.mpr ⟨hk,hkp⟩) (b:=6) (c:=2) (by
      intro R hr _
      rw [empty_inter,card_empty,add_zero]
      by_cases hkr : k ∈ R
      · rw [if_pos hkr]
        have := a.meet_four (by linarith only [hz]) hb hr (fun h => hkb (h ▸ hkr))
        omega
      rw [if_neg hkr,add_zero]
      exact (card_le_card inter_subset_left).trans hc.le)
  rw [hc,card_empty] at h
  push_cast at h
  change _ ≤ _ * a.x P H at h
  linarith only [a.split hh.sub.1,h,a.three he,hz]

theorem twelve_partner (hp : a.row a.J P) (hz : a.z P < 17/4) (hn : P.card = 12)
    (hh : a.row P H) (he : 5 ≤ H.card) : a.row P (P \ H) := by
  have hx : a.x P H < 5/4 := by linarith only [a.split hh.sub.1,hz,a.three he]
  have ht := a.second hp hh
  by_cases h : 7 ≤ H.card
  · apply a.whole hh
    have h₁ : 4 ≤ (P \ H).card ∧ (P \ H).card ≤ 5 := by
      rw [card_sdiff_of_subset hh.sub.1]; omega
    have hl : (4:ℝ) ≤ (P \ H).card := by exact_mod_cast h₁.1
    have hu : ((P \ H).card:ℝ) ≤ 5 := by exact_mod_cast h₁.2
    linarith only [hu,mul_lt_mul_of_pos_right hx
      (show 0 < ((P \ H).card:ℝ)-1 by linarith only [hl])]
  by_contra h'
  have aux (B) (hb : a.row P B) (hd : Disjoint H B) (hb' : 5 ≤ B.card)
      (h₆ : 6 ≤ B.card ∨ 6 ≤ H.card) : False := by
    have hu : P = H ∪ B := by
      rcases h₆ with h₆|h₆
      · exact a.fill hp hz hh hb hd.symm he h₆
      rw [union_comm]
      exact a.fill hp hz hb hh hd hb' h₆
    exact h' (a.partner hh hb hd.symm hu ▸ hb)
  rcases show H.card = 5 ∨ H.card = 6 by omega with h₅|h₆
  · have ht' := a.price hh (b:=5) fun B hb hd => by
      by_contra! hl
      exact aux B hb hd (by omega) (Or.inl hl)
    rw [hn,h₅] at ht'
    push_cast at ht'
    linarith only [ht',hx]
  have ht' := a.price hh (b:=4) fun B hb hd => by
    by_contra! hl
    exact aux B hb hd hl (Or.inr h₆.ge)
  rw [hn,h₆] at ht'
  push_cast at ht'
  linarith only [ht',hx]

/-! ## Price and possible large traces of a twelve-row -/

theorem max_twelve (hm : a.bounded 12) (hp : a.row a.J P) (he : P.card = 12) :
    a.z P < 17/4 ∧ a.β P + a.z P < 31/4 := by
  have hx := a.price hp (b:=12) fun R hr _ => hm R hr
  have hb := a.maximum (A:=a.J) (b:=12) hm
  rw [a.size,he] at hx
  rw [a.size] at hb
  push_cast at hx hb
  constructor
  · linarith only [a.cap,hx,a.split hp.sub.1]
  linarith only [a.cap,hx,hb,a.split hp.sub.1,a.beta_lower hp,a.un a.J P]

theorem twelve_seven (hm : a.bounded 12) (hp : a.row a.J P) (he : P.card = 12)
    (hh : a.row P H) : H.card ≠ 7 := by
  intro ht
  obtain ⟨hz,hw⟩ := a.max_twelve hm hp he
  obtain ⟨hf,hu⟩ := a.large_side hp.sub.1 (a.small hp) hh (by omega)
  have hb := a.twelve_partner hp hz he hh (by omega)
  have ht' : 5 ≤ (P \ H).card := by rw [card_sdiff_of_subset hh.sub.1]; omega
  linarith only [a.drop hh,a.beta_lower hh,hu,hz,hw,
    hf _ hb disjoint_sdiff_self_left,a.split hb.sub.1,a.three ht']

theorem twelve_pairs (hm : a.bounded 12) (hp : a.row a.J P) (he : P.card = 12) :
    a.pairs P := by
  intro H hh ht
  have hb := a.twelve_partner hp (a.max_twelve hm hp he).1 he hh ht
  have h := a.twelve_seven hm hp he hh
  have h' := a.twelve_seven hm hp he hb
  rw [card_sdiff_of_subset hh.sub.1] at h'
  have := a.second hp hh
  rcases show H.card = 6 ∨ H.card = 8 by omega with h₆|h₈
  · exact Or.inl ⟨h₆,hb⟩
  exact Or.inr h₈

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
