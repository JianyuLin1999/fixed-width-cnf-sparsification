import SixExtend

/-!
# Testing a six-set together with an exterior point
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

theorem side_in (hp : a.row a.J P) (hs : a.row P H) (he : 5 ≤ H.card)
    (hd : Disjoint P Q) (hx : a.row a.J X) (hX : P ∩ X = H)
    (hx' : ¬ X ⊆ P) (hdx : Disjoint Q X)
    (hr : a.row a.J R) (hR : P ∩ R = H) :
    Disjoint Q R ∧ R ⊆ P ∪ X := by
  rcases a.alternatives hp hs he hx hX hx' hr hR with h|h
  · rw [h]
    exact ⟨hd.symm.mono_right hs.sub.1,hs.sub.1.trans subset_union_left⟩
  rw [h]
  exact ⟨hdx,subset_union_right⟩

/-- The six demands on B and a double demand at k cost eight.
Rows tracing H cannot help with any of the eight demands. -/
theorem force_partner (hp : a.row a.J P) (hq : a.row a.J Q)
    (hd : Disjoint P Q) (he : 9 ≤ P.card) (hq' : 9 ≤ Q.card)
    (hh : a.row P H) (hb : a.row P B) (hbh : Disjoint B H)
    (hh' : 5 ≤ H.card) (hb' : B.card = 6) (hu : 2/3 ≤ a.u P H)
    (hx : a.row a.J X) (hX : P ∩ X = H) (hx' : ¬ X ⊆ P) (hdx : Disjoint Q X)
    (hk : k ∈ a.J) (hkp : k ∉ P) (hkq : k ∉ Q) (hkx : k ∉ X) :
    ∃ Y, a.row a.J Y ∧ Disjoint Q Y ∧ P ∩ Y = B ∧ k ∈ Y := by
  by_contra! hn
  have h : (B.card:ℝ) + 2 * 1 + 6 * a.u P H ≤ 6 * a.x a.J Q := by
    refine (add_le_add (add_le_add
      (a.demand hq (hb.sub.1.trans hp.sub.1) (hd.symm.mono_right hb.sub.1))
      (mul_le_mul_of_nonneg_left (a.at_point hq hk hkq) (by norm_num : (0:ℝ) ≤ 2)))
      (le_refl _)).trans ?_
    rw [a.trace_u hp.sub.1 hh,a.pool hq,amt,amt,amt,a.times,a.times,a.times,a.plus,a.plus]
    refine a.less fun R hr => ?_
    by_cases hr' : P ∩ R = H
    · obtain ⟨hdr,hs⟩ := a.side_in hp hh hh' hd hx hX hx' hdx hr hr'
      have ht : k ∉ R := fun h => hkx ((mem_union.mp (hs h)).resolve_left hkp)
      have hbR : B ∩ R = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr fun i hi hi' =>
          disjoint_left.mp hbh hi (hr' ▸ mem_inter.mpr ⟨hb.sub.1 hi,hi'⟩))
      simp [hr',hdr,ht,hbR]
    by_cases ht : Disjoint Q R
    · by_cases hkr : k ∈ R
      · have hl : (B ∩ R).card ≤ 4 := by
          by_contra! hg
          exact hn R hr ht (a.local_bound hp hb hr (fun h => hkp (h ▸ hkr)) he hg) hkr
        have hu' : ((B ∩ R).card:ℝ) ≤ 4 := by exact_mod_cast hl
        simp [hr',ht,hkr]
        linarith only [hu']
      have hl : ((B ∩ R).card:ℝ) ≤ 6 := by
        exact_mod_cast (card_le_card (inter_subset_left : B ∩ R ⊆ B)).trans hb'.le
      simp [hr',ht,hkr,hl]
    simp [hr',ht]
  rw [hb'] at h
  push_cast at h
  linarith only [a.pool_lt hq hq',hu,h]

/-! ## Reversing the restriction distinguishes two large classes -/

theorem exterior (hm : P.card + Q.card + X.card < 33 + (P ∩ X).card) :
    ∃ k ∈ a.J, k ∉ P ∧ k ∉ Q ∧ k ∉ X := by
  have h := card_union_add_card_inter P X
  have h' := card_union_le (P ∪ X) Q
  obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬ a.J ⊆ (P ∪ X) ∪ Q from fun t => by
    have := card_le_card t
    rw [a.size] at this
    omega)
  simp only [mem_union,not_or] at hn
  exact ⟨i,hi,hn.1.1,hn.2,hn.1.2⟩

theorem two_classes (hq : a.row a.J Q) (hk : k ∈ a.J) (hk' : k ∉ Q)
    {F G : Finset I → Prop}
    (hf : ∀ R, a.row a.J R → F R → Disjoint Q R ∧ k ∉ R)
    (hg : ∀ R, a.row a.J R → G R → Disjoint Q R ∧ k ∉ R)
    (he : ∀ R, a.row a.J R → F R → G R → False) :
    1 + a.amt a.J F + a.amt a.J G ≤ a.x a.J Q := by
  refine (add_le_add (add_le_add (a.at_point hq hk hk') (le_refl _)) (le_refl _)).trans ?_
  rw [a.pool hq,amt,amt,amt,amt,a.plus,a.plus]
  apply a.less
  intro R hr
  by_cases h : F R
  · obtain ⟨hd,ht⟩ := hf R hr h
    simp [h,hd,ht,show ¬ G R from he R hr h]
  by_cases h' : G R
  · obtain ⟨hd,ht⟩ := hg R hr h'
    simp [h,h',hd,ht]
  by_cases hd : Disjoint Q R
  · simpa only [no h,no h',yes hd,add_zero] using mark_le (Disjoint Q R ∧ k ∈ R)
  simp [h,h',hd]

theorem reverse_six (hp : a.row a.J P) (hq : a.row a.J Q)
    (hd : Disjoint P Q) (he : P.card = 12) (hq' : 9 ≤ Q.card) (hm : Q.card ≤ 11)
    (hh : H.card = 6) (h₂ : H ≠ B) (hb : a.row P B) (hb' : B.card = 6)
    (hu : 2/3 ≤ a.u P B)
    (hx : a.row a.J X) (hX : P ∩ X = H)
    (hl : 11 ≤ X.card) (hl' : X.card ≤ 12) (hz : a.z X < 25/6)
    (hy : a.row a.J Y) (hY : P ∩ Y = B) (hy' : ¬ Y ⊆ P)
    (hdy : Disjoint Q Y) (hyl : Y.card ≤ 12) : False := by
  obtain ⟨k,hk,hkp,hkq,hky⟩ := a.exterior (X:=Y) (P:=P) (Q:=Q)
    (by rw [hY];omega)
  have hX' : X ∩ P = H := (inter_comm X P).trans hX
  have nh : ¬ P ⊆ X := by
    intro ht
    rw [inter_eq_left.mpr ht] at hX
    have := congrArg card hX
    omega
  have hw : a.row X H := by
    rw [← hX']
    exact hp.tri_trace hx.sub.1 (by rw [hX'];omega) (by rw [hX'];omega)
  have hh' := a.short_other hz hw hh hl hl'
  have hg (R) (hr : a.row a.J R) (ht : X ∩ R = H) :
      Disjoint Q R ∧ k ∉ R ∧ P ∩ R ≠ B := by
    rcases a.alternatives hx hw (by omega) hp hX' nh hr ht with h|h
    · subst R
      have h₁ : H ⊆ P := hX ▸ inter_subset_left
      exact ⟨hd.symm.mono_right h₁,fun t => hkp (h₁ t),by rwa [inter_eq_right.mpr h₁]⟩
    subst R
    exact ⟨hd.symm,hkp,by rw [inter_self]; exact fun h => by have := congrArg card h;omega⟩
  have hf (R) (hr : a.row a.J R) (ht : P ∩ R = B) : Disjoint Q R ∧ k ∉ R := by
    obtain ⟨h₁,h₂⟩ := a.side_in hp hb (by omega) hd hy hY hy' hdy hr ht
    exact ⟨h₁,fun t => hky ((mem_union.mp (h₂ t)).resolve_left hkp)⟩
  have ht := a.two_classes hq hk hkq (F:=fun R => P ∩ R = B) (G:=fun R => X ∩ R = H)
    hf (fun R hr h => ⟨(hg R hr h).1,(hg R hr h).2.1⟩)
    (fun R hr h h' => (hg R hr h').2.2 h)
  rw [← a.trace_u hp.sub.1 hb,← a.trace_u hx.sub.1 hw] at ht
  linarith only [ht,a.pool_lt hq hq',hu,hh']

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
