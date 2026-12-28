import QuadSevenModel

/-!
# Internal mass on a seven-trace inside thirteen labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

theorem Family.quad_seven_pure (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hp : P.card = 13) (hz : left W w f T P < 9/2)
    (hq : RowAt f P Q) (he : Q.card = 7)
    {E : Finset I} (hE : E ⊆ Q) (h₃ : E.card = 3)
    (hu : ∀ R, RowAt f Q R → R.card + (E ∩ R).card ≤ 5) :
    mass w ((living W f P).filter fun v => omissions f P v ⊂ Q) < 1 := by
  have low (R) (hR : RowAt f P R) (h₁ : 5 ≤ R.card) : extra W w f P R < 3/2 := by
    have h₂ : 3 ≤ left W w f T R := by
      by_contra! hl
      have := (a.count_restriction hw hr hc ho R).trans (at_most_four (a.remaining hR.ne) hl)
      omega
    linarith only [h₂,hz,left_drop (W:=W) (w:=w) (T:=T) hR (le_refl _)]
  obtain ⟨S,hs,hd,hc'⟩ : ∃ S, RowAt f P S ∧ Disjoint Q S ∧ 5 ≤ S.card := by
    by_contra! hn
    have h₁ := a.cover hq (b:=4) (by
      intro S hs hd
      exact_mod_cast (show S.card ≤ 4 from Nat.le_of_lt_succ (hn S hs hd)))
    rw [hp,he] at h₁
    push_cast at h₁
    linarith only [h₁,low Q hq (by omega)]
  let D := pool W f P S
  have hsub : (living W f P).filter (fun v => omissions f P v ⊂ Q) ⊆
      D.filter (fun v => omissions f P v ⊂ Q) := by
    intro v hv
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    obtain ⟨hw,hr⟩ := mem_filter.mp hv
    have h := hs.in_pool (W:=W) hr (hd.symm.mono_right ht.1)
    exact mem_filter.mpr ⟨h (mem_filter.mpr ⟨hw,rfl⟩),ht⟩
  have hh : (Q.card:ℝ) + E.card + 5 * mass w (D.filter fun v => omissions f P v ⊂ Q) ≤
      10 * mass w D := by
    refine (add_le_add (add_le_add (a.count hs hq.sub.1 hd.symm)
      (a.count hs (hE.trans hq.sub.1) (hd.symm.mono_right hE))) (le_refl _)).trans ?_
    rw [mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun v h => ?_
    have hw := a.pos v
    split
    next ht =>
      have hr := (hs.neighbor h).1
      have hq' : RowAt f Q (omissions f P v) := by
        refine ⟨ht,hr.ne,v,?_⟩
        rw [omissions_inside hq.sub.1,inter_eq_right.mpr ht.1]
      have hb : ((omissions f P v).card:ℝ) + (E ∩ omissions f P v).card ≤ 5 := by
        exact_mod_cast hu _ hq'
      rw [inter_eq_right.mpr ht.1]
      linarith only [mul_le_mul_of_nonneg_left hb hw]
    next =>
      have ha : ((Q ∩ omissions f P v).card:ℝ) ≤ 7 := by
        exact_mod_cast (card_le_card (show Q ∩ omissions f P v ⊆ Q from inter_subset_left)).trans_eq he
      have hb : ((E ∩ omissions f P v).card:ℝ) ≤ 3 := by
        exact_mod_cast (card_le_card (show E ∩ omissions f P v ⊆ E from inter_subset_left)).trans_eq h₃
      linarith only [mul_le_mul_of_nonneg_left ha hw,mul_le_mul_of_nonneg_left hb hw]
  rw [he,h₃] at hh
  push_cast at hh
  have hl : mass w D < 3/2 := low S hs hc'
  linarith only [hh,hl,a.mono hsub]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
