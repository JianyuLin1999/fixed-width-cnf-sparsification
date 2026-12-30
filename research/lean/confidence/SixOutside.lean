import SixAllSides
import SixJoint

/-!
# Extensions and witnesses through an exterior label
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

structure Outside (P : Finset I) (M : Fin 4 → Finset I) (Q : Finset I) (k : I) :
    Prop extends a.Near P M where
  other : a.row a.J Q
  apart : Disjoint P Q
  big : 9 ≤ Q.card
  site : k ∈ a.J
  notP : k ∉ P
  notQ : k ∉ Q

def extendsSide (P H : Finset I) :=
  ∃ X, a.row a.J X ∧ P ∩ X = H ∧ ¬X ⊆ P
def marked (P : Finset I) (k : I) (H : Finset I) :=
  ∃ X, a.row a.J X ∧ P ∩ X = H ∧ k ∈ X
def openSide (P : Finset I) (k : I) (H : Finset I) :=
  a.extendsSide P H ∧ ¬a.marked P k H
def available (P Q : Finset I) (k : I) (H : Finset I) :=
  ∃ X, a.row a.J X ∧ P ∩ X = H ∧ k ∈ X ∧ Disjoint Q X

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem internal (hs : H ⊆ P) (ht : G ⊆ P) (hne : H ≠ G) :
    a.u a.J H + a.u a.J G < 1 := by
  have h : a.u a.J H + a.u a.J G ≤ a.amt a.J (fun R => R ⊆ P) := by
    rw [u,u,amt,amt,amt,a.plus]
    refine a.less fun R _ => ?_
    by_cases e : R = H
    · simp [e,hne,hs]
    by_cases t : R = G
    · subst R; simp [ht,e]
    simp [e,t,mark_nn]
  have hp := b.wide.ground
  have hm : 16 < (a.J \ P).card := by
    have := b.wide.top
    rw [card_sdiff_of_subset hp,a.size]
    omega
  have hv : 5 ≤ a.z (a.J \ P) :=
    seventeen_residual a.pos a.rank a.cost a.fam.inj a.opt hm
  linarith only [h,a.support_cost hp,hv,a.cap]

theorem fixed (hh : H ∈ a.sides P) (ht : ¬a.extendsSide P H) :
    1/2 < a.u a.J H := by
  refine (b.heavy hh).trans_le ?_
  rw [a.trace_u b.wide.ground (a.mem_sides.mp hh).1]
  apply a.inc
  intro R hr e
  have h : R ⊆ P := by
    by_contra hn
    exact ht ⟨R,hr,e,hn⟩
  exact (inter_eq_right.mpr h).symm.trans e

theorem single (hh : H ∈ a.sides P) (hg : G ∈ a.sides P)
    (ht : ¬a.extendsSide P H) (hu : ¬a.extendsSide P G) : H = G := by
  by_contra hn
  linarith only [b.internal (a.mem_sides.mp hh).1.sub.1 (a.mem_sides.mp hg).1.sub.1 hn,
    b.fixed hh ht,b.fixed hg hu]

theorem witness (hi : i ∈ P) :
    ∃ X, a.row a.J X ∧ Disjoint Q X ∧ k ∈ X ∧ i ∈ X ∧ a.row P (P ∩ X) := by
  have h : 0 < a.amt a.J (fun R => Disjoint Q R ∧ k ∈ R ∧ i ∈ R) := by
    have h₁ : 1 + 1 ≤ a.x a.J Q +
        a.amt a.J (fun R => Disjoint Q R ∧ k ∈ R ∧ i ∈ R) := by
      refine (add_le_add (a.at_point b.other b.site b.notQ)
        (a.at_point b.other (b.wide.ground hi) (disjoint_left.mp b.apart hi))).trans ?_
      rw [a.pool b.other,amt,amt,amt,amt,a.plus,a.plus]
      refine a.less fun R _ => ?_
      by_cases h : Disjoint Q R <;> by_cases h' : k ∈ R <;> by_cases h'' : i ∈ R <;>
        simp [h,h',h'']
    linarith only [a.pool_lt b.other b.big,h₁]
  obtain ⟨X,hx,d,hk,hi'⟩ := a.realize h
  have hm := a.first b.wide.host hx (fun e => b.notP (e ▸ hk))
  refine ⟨X,hx,d,hk,hi',a.trace hx b.wide.ground ⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩ ?_⟩
  intro ht
  rw [inter_eq_left.mpr ht] at hm
  have := b.low
  omega

end Outside

/-! ## Opposite sides cannot both be marked -/

theorem outer_pool (hp : P ⊆ a.J) (hh : a.row P H) :
    a.x P H = a.amt a.J (fun R => (P ∩ R).Nonempty ∧ Disjoint H (P ∩ R)) := by
  have h : a.x P H = a.amt P (fun R => R.Nonempty ∧ Disjoint H R) := by
    rw [a.pool hh]
    exact a.agree fun R hr => by simp [hr.ne]
  have h' : ¬Disjoint H P := by
    obtain ⟨i,hi⟩ := hh.ne
    exact fun d => disjoint_left.mp d hi (hh.sub.1 hi)
  rw [h,amt,a.lift_bill hp _ (by simp) (by simp [h'])]
  rfl

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem marked_cost (hh : H ∈ a.sides P) (hm : a.marked P k H)
    (hm' : a.marked P k (P \ H)) : 1/2 < a.u a.J H := by
  obtain ⟨X,hx,hX,hkx⟩ := hm'
  obtain ⟨Y,hy,hY,hky⟩ := hm
  obtain ⟨hr,hn⟩ := a.mem_sides.mp hh
  obtain ⟨hb,he⟩ := a.mem_sides.mp (b.wide.opp hh)
  obtain ⟨D,hd,m,hp,hc,ht⟩ := b.sample hh
  have hd' := hd.trans hr.sub.1
  have hdx : Disjoint X D := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp (hX ▸ mem_inter.mpr ⟨hd' hi',hi⟩ : i ∈ P \ H)).2 (hd hi')
  have h : (D.card:ℝ) ≤ m * a.x P (P \ H) + m * a.u a.J H := by
    refine (a.demand hx (hd'.trans b.wide.ground) hdx).trans ?_
    rw [a.outer_pool b.wide.ground hb,u,amt,amt,a.times,a.times,a.plus]
    refine a.less fun R hR => ?_
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
    by_cases h₀ : (D ∩ R).Nonempty
    · by_cases d : Disjoint X R
      · have h₁ : P ∩ R ⊆ H := by
          intro i hi
          obtain ⟨hi,hj⟩ := mem_inter.mp hi
          by_contra hi'
          have hu : i ∈ P ∩ X := by rw [hX];exact mem_sdiff.mpr ⟨hi,hi'⟩
          exact disjoint_left.mp d (mem_inter.mp hu).2 hj
        have hs : (P ∩ R).Nonempty := h₀.mono (inter_subset_inter hd' Subset.rfl)
        have h₂ : Disjoint (P \ H) (P ∩ R) := disjoint_sdiff_self_left.mono_right h₁
        rw [yes d,yes (And.intro hs h₂),one_mul,mul_one]
        by_cases t : m < (D ∩ R).card
        · have hw := a.trace hR b.wide.ground hs (fun h => hr.sub.2
            ((inter_eq_left.mpr h).ge.trans h₁))
          have hg := ht _ hw h₁ (by rw [← inter_assoc,inter_eq_left.mpr hd'];exact t)
          have e := (a.alternatives b.wide.host hr hn hy hY (fun h =>
            b.notP (h hky)) hR (Subset.antisymm h₁ hg)).resolve_right
              (fun e => disjoint_left.mp d hkx (e.symm ▸ hky))
          subst R
          rw [yes rfl,inter_eq_left.mpr hd,hc]
          push_cast
          linarith
        have hu : ((D ∩ R).card:ℝ) ≤ m := by exact_mod_cast le_of_not_gt t
        exact hu.trans (le_add_of_nonneg_right (mul_nonneg hm (mark_nn _)))
      rw [no d,zero_mul]
      exact add_nonneg (mul_nonneg hm (mark_nn _)) (mul_nonneg hm (mark_nn _))
    rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,Nat.cast_zero,mul_zero]
    exact add_nonneg (mul_nonneg hm (mark_nn _)) (mul_nonneg hm (mark_nn _))
  rw [hc] at h
  push_cast at h
  have ht' : 2 ≤ a.x P (P \ H) + a.u a.J H := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast hp)
    linarith only [h]
  linarith only [ht',a.large_cheap b.wide.host hb he]

theorem no_opposite (hh : H ∈ a.sides P) (hm : a.marked P k H) :
    ¬a.marked P k (P \ H) := by
  intro ht
  have hs := (a.mem_sides.mp hh).1
  have he : H ≠ P \ H := by
    obtain ⟨i,hi⟩ := hs.ne
    intro e
    have h : i ∈ P \ H := by rw [← e];exact hi
    exact (mem_sdiff.mp h).2 hi
  have ho := b.marked_cost (b.wide.opp hh) ht
    (by rw [Finset.sdiff_sdiff_eq_self hs.sub.1];exact hm)
  linarith only [b.internal hs.sub.1 sdiff_subset he,ho,b.marked_cost hh hm ht]

end Outside

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
