import SixDeficit

/-!
# An upper count with a correction for traces of size eight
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

/-- The only intermediate size above four other than eight is six,
and a six has an opposite. -/
def pairs (P : Finset I) : Prop :=
  ∀ H, a.row P H → 5 ≤ H.card → (H.card = 6 ∧ a.row P (P \ H)) ∨ H.card = 8

def confined (P Q : Finset I) : Prop :=
  ∀ R, a.row a.J R → Disjoint Q R → (P ∩ R).card = 6 → R ⊆ P

theorem cut (hp : a.row a.J P) (he : P.card = 12)
    (hr : a.row a.J R) (hn : R ≠ P) (hh : 5 ≤ (P ∩ R).card) : a.row P (P ∩ R) :=
  hr.tri_trace hp.sub.1 (by omega) (by have := a.first hp hr (Ne.symm hn);omega)

theorem only_inside (hm : a.bounded 12) (hi : a.intersecting 12)
    (hp : a.row a.J P) (he : P.card = 12) (hq : a.row a.J Q)
    (hd : Disjoint P Q) (hq' : 9 ≤ Q.card) (hu : a.pairs P) : a.confined P Q := by
  intro R hr hr' he'
  by_contra ht
  have h := a.cut hp he hr (fun h => ht (by rw [h])) (by omega)
  have h₁ := ((hu _ h (by omega)).resolve_right (by omega)).2
  have hl : (P \ (P ∩ R)).card = 6 := by rw [card_sdiff_of_subset h.sub.1];omega
  exact a.no_available hm hi hp he hq hd hq' h h₁ disjoint_sdiff_self_left
    he' hl hr rfl ht hr'

theorem eight_sum (hp : a.row a.J P) (he : P.card = 12) :
    a.eights P = a.amt a.J (fun R => (P ∩ R).card = 8) :=
  a.lift_bill hp.sub.1 (fun R => mark (R.card = 8)) (by simp) (by simp [he])

theorem eight_zero (hl : ∀ H, a.row P H → H.card ≠ 8) : a.eights P = 0 := by
  rw [← a.zero P]
  exact a.agree fun R hr => no (hl _ hr)

theorem corrected (hp : a.row a.J P) (he : P.card = 12) (hq : a.row a.J Q)
    (hd : Disjoint P Q) (hu : a.pairs P) (hc : a.confined P Q) :
    12 ≤ 4 * a.x a.J Q + 8 * a.u a.J P + 2 * a.internalSix P + 4 * a.eights P := by
  have h := a.demand hq hp.sub.1 hd.symm
  rw [he] at h
  push_cast at h
  refine h.trans ?_
  rw [a.pool hq,a.eight_sum hp he,u,internalSix,amt,amt,amt,amt,
    a.times,a.times,a.times,a.times,a.plus,a.plus,a.plus]
  apply a.less
  intro R hr
  have h₁ := mark_nn (R ⊆ P ∧ R.card = 6)
  have h₂ := mark_nn ((P ∩ R).card = 8)
  have h₃ := mark_nn (R = P)
  by_cases hd' : Disjoint Q R
  · by_cases hn : R = P
    · subst R
      norm_num [he,hd.symm]
    rw [yes hd',one_mul]
    by_cases h₄ : 5 ≤ (P ∩ R).card
    · rcases hu _ (a.cut hp he hr hn h₄) h₄ with ⟨h₅,_⟩|h₅
      · have hs := hc _ hr hd' h₅
        have ht : R.card = 6 := by rwa [inter_eq_right.mpr hs] at h₅
        norm_num [hs,ht,hn,h₅]
      rw [yes h₅,h₅]
      push_cast
      linarith only [h₁,h₃]
    have hle : ((P ∩ R).card:ℝ) ≤ 4 := by exact_mod_cast (show (P ∩ R).card ≤ 4 by omega)
    linarith only [h₁,h₂,h₃,hle]
  rw [no hd']
  linarith only [h₁,h₂,h₃]

theorem finish_twelve (hm : a.bounded 12) (hi : a.intersecting 12)
    (hp : a.row a.J P) (he : P.card = 12) (hu : a.pairs P)
    (hw : 7 + a.eights P / 2 ≤ a.β P + a.z P) : False := by
  obtain ⟨Q,hq,hd,hq'⟩ := a.opposite hp (by omega)
  have hc := a.only_inside hm hi hp he hq hd hq' hu
  have hh : 0 ≤ a.internalSix P := a.nn _ _
  linarith only [a.corrected hp he hq hd hu hc,hh,a.short_one hm hi hp he,hw,
    a.pool_lt hq hq',(a.twelve_price hm hi hp he).2,a.beta_big hp (by omega)]

/-! ## A full three-cube and the ordering of the two pool costs -/

theorem oct (hh : H ⊆ a.J) (he : H.card = 8) (hz : a.z H < 7/2) :
    Octet a.W a.w a.f a.T H := by
  refine ⟨a.fam,he,hz,?_,fun _ hr => a.two (hr.trans hh),a.focus.separated.sub hh⟩
  intro R hr
  apply a.fam.four_below_three
  linarith only [a.drop hr,hz]

theorem cube (hh : H ⊆ a.J) (he : H.card = 8) (hz : a.z H < 7/2) :
    ∃ D, OctAxes a.f H D ∧ CubeSix H D ∧ FaceRows a.f H D 3 := by
  have b := a.oct hh he hz
  obtain ⟨D,hd,hs,ht⟩ := b.pairs
  have d : OctAxes a.f H D := ⟨hd,hs,ht⟩
  have c := d.cube b fun i => (a.opt i).1
  refine ⟨D,d,c,⟨⟨he,hd,fun A ha => (hs A ha).1.sub.1,ht,c.sep⟩,fun A ha =>
    (hs A ha).1,fun A ha B hb => (hs A ha).2.trans (hs B hb).2.symm,?_⟩⟩
  intro R hr
  have hn := card_pos.mpr hr.ne
  have hm := b.small R hr
  have hu := b.no_three hr
  by_cases h₄ : R.card = 4
  · have h := d.four b hr h₄
    have h' : 1 ≤ (octMiss D R).card :=
      card_pos.mpr ⟨_,mem_filter.mpr ⟨ht _ h,disjoint_sdiff_self_left⟩⟩
    refine ⟨Or.inl h,?_⟩
    rw [h₄]
    exact le_trans (by decide : 2^3 ≤ 4 * (2:ℕ)^1)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h'))
  have h₂ := d.two_missing b c hr (by omega)
  refine ⟨Or.inr h₂,?_⟩
  by_cases h : R.card = 2
  · rw [h]
    exact le_trans (by decide : 2^3 ≤ 2 * (2:ℕ)^2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h₂))
  obtain ⟨i,hi⟩ := card_eq_one.mp (show R.card = 1 by omega)
  subst R
  have hi' : i ∈ H := hr.sub.1 (mem_singleton_self i)
  have h : octMiss D {i} = octAway D i := by ext; simp [octMiss,octAway]
  rw [h,d.away_size hi',card_singleton,one_mul]

theorem small_side (hm : a.bounded 12) (hp : a.row a.J P) (hq : a.row a.J Q)
    (he : P.card = 12) (hd : Disjoint P Q) (hx : a.x a.J Q ≤ a.x a.J P)
    (hh : a.row P H) : H.card ≠ 8 := by
  intro ht
  obtain ⟨_,_,_,d⟩ := a.cube (hh.sub.1.trans hp.sub.1) ht
    (by linarith only [a.drop hh,a.small hp])
  have := d.eight_forces_fourteen a.fam hp hq hd
    (fun R hr => (hm _ hr).trans he.ge) hh a.cap hx a.size
  omega

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
