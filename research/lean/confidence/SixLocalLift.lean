import SixFit

/-!
# Uniqueness of an extension within a row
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

theorem local_uniq (hp : a.row a.J P) (hh : a.row P H)
    (hc : a.row H C) (he : 3 ≤ C.card) (hx : a.row P X) (hy : a.row P Y)
    (hX : H ∩ X = C) (hY : H ∩ Y = C) (hx' : ¬X ⊆ H) (hy' : ¬Y ⊆ H) : X = Y := by
  have sub (A B) (ha : a.row P A) (hb : a.row P B)
      (h₁ : H ∩ A = C) (h₂ : H ∩ B = C) (h₃ : ¬B ⊆ H) : A ⊆ B := by
    by_contra ht
    obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ H ⊆ A from fun h =>
      hc.sub.2 (h₁ ▸ (inter_eq_left.mpr h).ge))
    obtain ⟨j,hj,hj'⟩ := not_subset.mp ht
    obtain ⟨k,hk,hk'⟩ := not_subset.mp h₃
    have h : 3 ≤ a.x P C := a.fam.cyclic_gain hh ha hb hi hi' hj hj' hk hk'
      hc.sub.1 (h₁ ▸ inter_subset_right) (h₂ ▸ inter_subset_right)
    have h' := hc.sub.1.trans hh.sub.1
    linarith only [h,a.small hp,a.two (h'.trans hp.sub.1) he,a.split h']
  exact Subset.antisymm (sub X Y hx hy hX hY hy') (sub Y X hy hx hY hX hx')

theorem large_cheap (hp : a.row a.J P) (hh : a.row P H) (he : 5 ≤ H.card) :
    a.x P H < 3/2 := by linarith only [a.small hp,a.split hh.sub.1,a.three he]

theorem below_seven (hp : a.row a.J P) (hh : a.row P H) : a.z H < 7/2 := by
  linarith only [a.small hp,a.drop hh]

theorem hit_half (hh : a.row P H) (hx : a.x P H < 3/2) (hk : k ∈ P \ H)
    (hd : D ⊆ P \ H) {m : ℕ} (hm : 0 < m) (he : D.card = 2*m) :
    ∃ R, a.row P R ∧ Disjoint H R ∧ k ∈ R ∧ m < (D ∩ R).card := by
  by_contra! hn
  have h := QuadDozen.bill a.fam hh hd (empty_subset _) hk (b:=2*m) (c:=m) (by
    intro R hr d
    rw [empty_inter,card_empty]
    have := card_le_card (inter_subset_left : D ∩ R ⊆ D)
    by_cases h : k ∈ R
    · rw [if_pos h]
      have := hn R hr d h
      omega
    rw [if_neg h]
    omega)
  change _ ≤ _ * a.x P H at h
  rw [he,card_empty] at h
  push_cast at h
  have ht : (0:ℝ) < m := by exact_mod_cast hm
  linarith only [h,mul_lt_mul_of_pos_left hx ht]

/-! ## A half measure on the complement of a four-side -/

def sampled (A C : Finset I) : Prop :=
  ∃ D ⊆ C, ∃ m : ℕ, 0 < m ∧ D.card = 2 * m ∧
    ∀ R, a.row A R → R ⊆ C → m < (D ∩ R).card → C ⊆ R

open Seven

set_option maxHeartbeats 2200000 in
theorem sample_triple (b : Seven a.W a.w a.f a.T A) (hc : a.row A C)
    (he : C.card = 3) : a.sampled A C := by
  obtain ⟨g,d⟩ := b.model a.opt
  obtain ⟨j,e⟩ := d.cover _ hc he.ge
  have t : (side j).card = 3 := by rw [← card_image_of_injective _ d.inj,e,he]
  have table : ∀ j, (side j).card = 3 →
      ∃ p q r, p ≠ q ∧ side j = {p,q,r} ∧
        ∀ l, r ∈ side l → p ∈ side l ∨ q ∈ side l := by decide
  obtain ⟨p,q,r,hpq,hs,ht⟩ := table j t
  rw [hs,image_insert,image_insert,image_singleton] at e
  subst C
  have hn := d.inj.ne hpq
  refine ⟨{g p,g q},by simp,1,by decide,by simp [hn],?_⟩
  intro R hr _ h
  have h₁ := inter_eq_left.mp (eq_of_subset_of_card_le
    (inter_subset_left : ({g p,g q}:Finset I) ∩ R ⊆ {g p,g q}) (by rw [card_pair hn];exact h))
  obtain ⟨h₂,h₃⟩ := insert_subset_iff.mp h₁
  have h₄ := singleton_subset_iff.mp h₃
  have h₅ : g r ∈ R := by
    by_contra h₆
    exact d.no_pair b hr h₂ h₄ h₆ ht
  exact insert_subset h₂ (insert_subset h₄ (singleton_subset_iff.mpr h₅))

theorem sample_square (b : Octet a.W a.w a.f a.T A) (he : C.card = 4) :
    a.sampled A C := by
  refine ⟨C,Subset.rfl,2,by decide,he,?_⟩
  intro R hr hs h
  rw [inter_eq_right.mpr hs] at h
  have := b.no_three hr
  exact (eq_of_subset_of_card_le hs (by omega)).ge

theorem local_sample (hp : a.row a.J P) (ha : a.row P A) (he : 7 ≤ A.card)
    (hc : a.row A F) (hf : F.card = 4) : a.row A (A \ F) ∧ a.sampled A (A \ F) := by
  have ht := a.second hp ha
  have hs := ha.sub.1.trans hp.sub.1
  have hz := a.below_seven hp ha
  rcases show A.card = 7 ∨ A.card = 8 by omega with h|h
  · have b := a.seven hs h hz
    have d := b.four_three hc hf
    exact ⟨d,a.sample_triple b d (by rw [card_sdiff_of_subset hc.sub.1,h,hf])⟩
  have b := a.oct hs h hz
  exact ⟨b.other_half hc hf,a.sample_square b (by rw [card_sdiff_of_subset hc.sub.1,h,hf])⟩

/-! ## Class weights from a half measure -/

theorem sampled_half (hc : a.row A C) (hs : a.sampled A C) (hb : a.row A (A \ C)) :
    2 ≤ a.x A (A \ C) + a.u A C := by
  obtain ⟨D,hd,m,hm,he,ht⟩ := hs
  have h : (D.card:ℝ) ≤ m * a.x A (A \ C) + m * a.u A C := by
    refine (a.demand hb (hd.trans hc.sub.1) (disjoint_sdiff_self_left.mono_right hd)).trans ?_
    rw [a.pool hb,u,amt,amt,a.times,a.times,a.plus]
    refine a.less fun R hr => ?_
    by_cases e : R = C
    · subst R; simp [disjoint_sdiff_self_left,inter_eq_left.mpr hd,he,two_mul]
    by_cases d : Disjoint (A \ C) R
    · have s := a.sdiff_alt hb hr d.symm
      rw [Finset.sdiff_sdiff_eq_self hc.sub.1] at s
      have hl : (D ∩ R).card ≤ m := le_of_not_gt fun h =>
        e (Subset.antisymm s (ht _ hr s h))
      simp [e,d];exact_mod_cast hl
    simp [e,d]
  rw [he] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast hm)
  linarith only [h]

theorem local_four_heavy (hs : A ⊆ a.J) (hz : a.z A < 7/2) (hc : a.row A C)
    (he : C.card = 4) (hb : a.row A (A \ C)) (hn : 7 ≤ A.card) :
    1/2 < a.u A C := by
  have h₃ : 3 ≤ (A \ C).card := by rw [card_sdiff_of_subset hc.sub.1];omega
  have h : a.sampled A C := by
    refine ⟨C,Subset.rfl,2,by decide,he,fun R hr _ hm => ?_⟩
    by_contra ht
    have hx := a.meet_two hs (by linarith only [hz]) hc hr
      (fun e => ht e.le)
    omega
  linarith only [a.sampled_half hc h hb,a.two (hb.sub.1.trans hs) h₃,a.split hb.sub.1,hz]

theorem local_three_heavy (b : Seven a.W a.w a.f a.T A) (hs : A ⊆ a.J)
    (hc : a.row A C) (he : C.card = 3) (hb : a.row A (A \ C)) :
    1/2 < a.u A C := by
  have h₃ : 3 ≤ (A \ C).card := by rw [card_sdiff_of_subset hc.sub.1,b.size,he];decide
  linarith only [a.sampled_half hc (a.sample_triple b hc he) hb,
    a.two (hb.sub.1.trans hs) h₃,a.split hb.sub.1,b.low]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
