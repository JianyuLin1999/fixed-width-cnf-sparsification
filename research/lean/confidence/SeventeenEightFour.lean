import SeventeenAvoid

/-!
# Complementary pairs in a four-element trace on a six-row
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

variable {A B : Finset I}

structure FourTrace (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ)
    (J Q A : Finset I) (l : I) : Prop where
  six : SixChoice W w f T J Q
  row : RowAt f Q A
  size : A.card = 4
  small : ∀ S, RowAt f A S → S.card ≤ 2
  reach : ∀ i ∈ A, 2 - extra W w f J Q ≤ mass w ((living W f A \ f l) \ f i)
  low : left W w f T A < 13/6
  tight : left W w f T A < 2 + (2 - extra W w f J Q)
  pos : 0 < 2 - extra W w f J Q

theorem SixChoice.four_trace (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (he : A.card = 4) :
    ∃ l, FourTrace W w f T J Q A l := by
  obtain ⟨l,hl,hl'⟩ := not_subset.mp (show ¬ (J \ Q) ⊆
      ((J \ Q).filter fun k => through W f Q A k) from by
    intro hs
    have ht := (card_le_card hs).trans (a.avoid_large ho ha (by omega))
    rw [card_sdiff_of_subset a.row.sub.1,a.size,a.n] at ht
    omega)
  have ht := a.bad.fam.price_drop ha
  have hs := a.bad.fam.three_strict ho (a.bad.separated.sub (ha.sub.1.trans a.row.sub.1))
    (show 3 ≤ A.card by omega)
  refine ⟨l,a,ha,he,?_,fun i hi => a.reach ho ha (by omega) hl
    (fun h => hl' (mem_filter.mpr ⟨hl,h⟩)) hi,by linarith only [ht,a.cheap],
    by linarith only [ht,a.gap],by linarith only [ht,a.gap,hs]⟩
  intro S hr
  by_contra! h
  have hu := a.bad.fam.three_strict ho
    (a.bad.separated.sub (hr.sub.1.trans (ha.sub.1.trans a.row.sub.1))) h
  linarith only [hu,a.cheap,ht,a.bad.fam.price_drop hr]

theorem FourTrace.pair_cost (b : FourTrace W w f T J Q A l)
    (hr : RowAt f A R) (he : R.card = 2) :
    extra W w f A R + 1 < left W w f T A := by
  have ht : 1 < left W w f T R := by
    by_contra! h
    have := b.six.bad.fam.cut_base
      (b.six.bad.separated.sub (hr.sub.1.trans (b.row.sub.1.trans b.six.row.sub.1))) h
    omega
  linarith only [ht,left_drop (W:=W) (T:=T) (w:=w) hr (le_refl _)]

theorem FourTrace.pair_mass (b : FourTrace W w f T J Q A l)
    (hr : RowAt f A R) (he : R.card = 2) :
    5/6 < mass w ((living W f A).filter fun v => omissions f A v = A \ R) := by
  let U := pool W f A R
  let P := A \ R
  have hp : P.card = 2 := by unfold P;rw [card_sdiff_of_subset hr.sub.1,b.size,he]
  have h : (P.card:ℝ) ≤ mass w U + mass w (U.filter fun v => omissions f A v = P) := by
    refine (b.six.bad.fam.count hr (show P ⊆ A from sdiff_subset)
      disjoint_sdiff_self_right).trans ?_
    rw [mass,mass,sum_filter,←sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    split
    next hv' =>
      rw [hv',inter_self,hp]
      push_cast
      linarith
    next hv' =>
      have hu := b.small _ (hr.neighbor hv).1
      have hh : (P ∩ omissions f A v).card ≤ 1 := by
        by_contra! hn
        have hs := eq_of_subset_of_card_le
          (show P ∩ omissions f A v ⊆ P from inter_subset_left) (by omega)
        have ht := eq_of_subset_of_card_le
          (show P ∩ omissions f A v ⊆ omissions f A v from inter_subset_right) (by omega)
        exact hv' (ht.symm.trans hs)
      have h₂ : ((P ∩ omissions f A v).card:ℝ) ≤ 1 := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_left h₂ (b.six.bad.fam.pos v)]
  have h₁ : mass w U + 1 < left W w f T A := b.pair_cost hr he
  have h₂ := b.six.bad.fam.mono (show U.filter (fun v => omissions f A v = P) ⊆
      (living W f A).filter (fun v => omissions f A v = P) from by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,(hr.neighbor hv).1⟩,hv'⟩)
  rw [hp] at h
  push_cast at h
  change 5/6 < mass w ((living W f A).filter fun v => omissions f A v = P)
  linarith only [h,h₁,h₂,b.low]

theorem FourTrace.pair_opp (b : FourTrace W w f T J Q A l)
    (hr : RowAt f A R) (he : R.card = 2) : RowAt f A (A \ R) := by
  have hm := b.pair_mass hr he
  rcases ((living W f A).filter fun v => omissions f A v = A \ R).eq_empty_or_nonempty with h|⟨v,hv⟩
  · rw [h,mass,sum_empty] at hm
    norm_num at hm
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  exact hv' ▸ (mem_filter.mp hv).2

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
