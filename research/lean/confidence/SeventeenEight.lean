import SeventeenEightCorner
import SeventeenSevenLocal

/-!
# An eight-row is impossible in a focused failure of size seventeen below five
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

theorem Failure.oct_weight (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17)
    (hz : left W w f T J < 5) (hq : RowAt f J Q) (he : Q.card = 8) :
    3/2 ≤ extra W w f J Q := by
  by_contra! hh
  obtain ⟨P,hp,hd,hb⟩ : ∃ P, RowAt f J P ∧ Disjoint Q P ∧ P.card = 7 := by
    by_contra! h
    have hm := a.fam.cover hq (b:=6) (fun R hr hd => by
      have h₇ := h R hr hd
      have h₈ : R.card ≠ 8 := fun e => hh.not_ge (a.cost_with_eight hn hq hr hd e)
      have := a.eight_row hn hr
      exact_mod_cast (show R.card ≤ 6 by omega))
    rw [hn,he] at hm
    norm_num at hm
    linarith only [hm,hh]
  have hu : left W w f T P < 7/2 := by
    linarith only [hz,left_drop (T:=T) hp (a.cost_with_eight hn hp hq hd.symm he)]
  obtain ⟨E,hE,he',hg⟩ := a.seven_special ho hn hp hb hu
  obtain ⟨i,hi,h⟩ := not_subset.mp (show ¬ J ⊆ P ∪ Q from by
    intro hs
    have := (card_le_card hs).trans (card_union_le P Q)
    omega)
  have hip : i ∉ P := fun ht => h (mem_union_left _ ht)
  have hiq : i ∉ Q := fun ht => h (mem_union_right _ ht)
  have hv : 1 ≤ mass w (pool W f J Q \ f i) := by
    rw [pool_charge hi]
    exact a.fam.charge hq hi hiq
  have hc : (P.card:ℝ) + E.card + 5 * mass w (pool W f J Q \ f i) ≤
      10 * extra W w f J Q := by
    refine (add_le_add (add_le_add (a.fam.count hq hp.sub.1 hd)
      (a.fam.count hq (hE.trans hp.sub.1) (hd.mono_right hE))) (le_refl _)).trans ?_
    have ha : pool W f J Q \ f i = (pool W f J Q).filter fun v => v ∉ f i := by
      ext; simp
    rw [ha,show extra W w f J Q = mass w (pool W f J Q) from rfl,
      mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have hw := a.fam.pos v
    split
    next hx =>
      have hne : P ≠ omissions f J v := fun e => hip (e.symm ▸ mem_omissions.mpr ⟨hi,hx⟩)
      have h₄ := a.four_inter hn hp (hq.neighbor hv).1 hne
      have hs : (P ∩ omissions f J v).card + (E ∩ omissions f J v).card ≤ 5 := by
        by_cases ht : (P ∩ omissions f J v).Nonempty
        · have hr : RowAt f P (P ∩ omissions f J v) := by
            refine ⟨⟨inter_subset_left,fun hs => ?_⟩,ht,v,omissions_inside hp.sub.1 v⟩
            have := card_le_card hs
            omega
          have ht := hg _ hr
          rw [←inter_assoc,inter_eq_left.mpr hE] at ht
          exact ht
        have hm := not_nonempty_iff_eq_empty.mp ht
        have := (card_le_card (inter_subset_left (s₁:=E) (s₂:=omissions f J v))).trans_eq he'
        rw [hm,card_empty]
        omega
      have hs' : ((P ∩ omissions f J v).card:ℝ) + (E ∩ omissions f J v).card ≤ 5 :=
        by exact_mod_cast hs
      linarith only [mul_le_mul_of_nonneg_left hs' hw]
    next =>
      have h₇ : ((P ∩ omissions f J v).card:ℝ) ≤ 7 := by
        exact_mod_cast (card_le_card inter_subset_left).trans_eq hb
      have h₃ : ((E ∩ omissions f J v).card:ℝ) ≤ 3 := by
        exact_mod_cast (card_le_card inter_subset_left).trans_eq he'
      linarith only [mul_le_mul_of_nonneg_left h₇ hw,mul_le_mul_of_nonneg_left h₃ hw]
  rw [hb,he'] at hc
  push_cast at hc
  linarith only [hc,hv,hh]

theorem Failure.exclude_eight (a : Failure W w f T J 4)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17) (hz : left W w f T J < 5)
    (hq : RowAt f J Q) (he : Q.card = 8) : False := by
  have ht : left W w f T Q < 7/2 := by
    linarith only [hz,left_drop (T:=T) hq (a.oct_weight ho hn hz hq he)]
  exact a.oct_contra ho hn hz hq (a.octet hw hr hc ho hq he ht)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
