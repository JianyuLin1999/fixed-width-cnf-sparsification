import QuadSmallDonor

/-!
# The internal mass of an eight-trace on thirteen labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

theorem Family.quad_small (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f P)
    (hp : P.card = 13) (hz : left W w f T P < 9/2)
    (hq : RowAt f P Q) (he : Q.card = 8) :
    mass w ((living W f P).filter fun v => omissions f P v ⊂ Q) < 1 := by
  let B := P \ Q
  let D := pool W f P B
  have hb : B.card = 5 := by unfold B;rw [card_sdiff_of_subset hq.sub.1,hp,he]
  have low (R) (hR : R ⊆ P) (h₁ : 5 ≤ R.card) : extra W w f P R < 3/2 := by
    have h₂ : 3 ≤ left W w f T R := by
      by_contra! hl
      have := (a.count_restriction hw hr hc ho R).trans
        (at_most_four (a.remaining (card_pos.mp (by omega))) hl)
      omega
    unfold left at hz h₂
    linarith only [h₂,hz,extra_add (W:=W) (w:=w) (f:=f) hR]
  by_contra! hm
  have hsub : (living W f P).filter (fun v => omissions f P v ⊂ Q) ⊆
      D.filter (fun v => omissions f P v ⊂ Q) := by
    intro v hv
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    obtain ⟨hw,hr⟩ := mem_filter.mp hv
    obtain ⟨i,hi⟩ := hr.ne
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_core.mpr ⟨hw,fun j hj => ?_⟩,
      fun h => (mem_omissions.mp hi).2 (core_in (mem_omissions.mp hi).1 h)⟩,ht⟩
    exact by_contra fun h => (mem_sdiff.mp hj).2
      (ht.1 (mem_omissions.mpr ⟨(mem_sdiff.mp hj).1,h⟩))
  have hl := hm.trans (a.mono hsub)
  have hx : 1 ≤ extra W w f P B :=
    hl.trans (a.mono (show D.filter (fun v => omissions f P v ⊂ Q) ⊆ D from filter_subset _ _))
  have hz' : left W w f T B < 7/2 := by
    unfold left at hz ⊢
    linarith only [hz,hx,extra_add (W:=W) (w:=w) (f:=f) (show B ⊆ P from sdiff_subset)]
  have hB := a.quad_small_donor ho hs hq hb (low Q hq.sub.1 (by omega)) hz'
  have hd : Disjoint B Q := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have hh : (Q.card:ℝ) + 4 * mass w (D.filter fun v => omissions f P v ⊂ Q) ≤
      8 * mass w D := by
    refine (add_le_add (a.count hB hq.sub.1 hd) (le_refl _)).trans ?_
    rw [mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun v h => ?_
    have hw := a.pos v
    split
    next ht =>
      have hq' : RowAt f Q (omissions f P v) := by
        refine ⟨ht,(hB.neighbor h).1.ne,v,?_⟩
        rw [omissions_inside hq.sub.1,inter_eq_right.mpr ht.1]
      have hc : ((omissions f P v).card:ℝ) ≤ 4 := by
        exact_mod_cast a.four_below_three
          (show left W w f T (omissions f P v) < 3 by
            linarith only [hz,a.price_drop hq,a.price_drop hq'])
      rw [inter_eq_right.mpr ht.1]
      linarith only [mul_le_mul_of_nonneg_left hc hw]
    next =>
      have hc : ((Q ∩ omissions f P v).card:ℝ) ≤ 8 := by
        exact_mod_cast (card_le_card (show Q ∩ omissions f P v ⊆ Q from inter_subset_left)).trans_eq he
      linarith only [mul_le_mul_of_nonneg_left hc hw]
  rw [he] at hh
  push_cast at hh
  have hu : mass w D < 3/2 := low B sdiff_subset hb.ge
  linarith only [hh,hl,hu]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
