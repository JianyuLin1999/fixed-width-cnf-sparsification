import QuadEnvelope
import QuadGrowth

/-!
# A candidate family below price six
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

/-- The 33 labels that would violate the residual bound at price six.
All row restrictions below are taken in the same weighted graph. -/
structure Six (V : Type u) [DecidableEq V] (I : Type v) where
  graph : Graph V
  W : Finset V
  w : V → ℝ
  T : ℝ
  f : I → Finset V
  J : Finset I
  pos : ∀ v, 0 < w v
  rank : ranked graph W 2
  cost : Costly graph w T
  opt : ∀ i, Pure graph W w T (f i)
  size : J.card = 33
  cap : left W w f T J < 6
  focus : Failure W w f T J 5

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

abbrev z (P : Finset I) := left a.W a.w a.f a.T P
abbrev x (P Q : Finset I) := extra a.W a.w a.f P Q
abbrev row (P Q : Finset I) := RowAt a.f P Q

theorem fam : Family a.W a.w a.f a.T := a.focus.fam

theorem drop (hp : a.row A P) : a.z P ≤ a.z A - 1 := a.fam.price_drop hp

theorem split (hp : P ⊆ A) : a.x A P + a.z P = a.z A := by
  unfold z left x
  linarith only [extra_add (W:=a.W) (f:=a.f) (w:=a.w) hp]

theorem one (hp : P ⊆ a.J) (hn : 2 ≤ P.card) : 1 < a.z P :=
  lt_of_not_ge fun h => by
    have := a.fam.cut_base (a.focus.separated.sub hp) h
    omega

theorem two (hp : P ⊆ a.J) (hn : 3 ≤ P.card) : 2 < a.z P :=
  a.fam.three_strict a.opt (a.focus.separated.sub hp) hn

theorem three (hn : 5 ≤ P.card) : 3 ≤ a.z P := by
  by_contra! ht
  have := a.fam.four_below_three ht
  omega

theorem strict (hp : P ⊆ a.J) (hn : 6 ≤ P.card) : 3 < a.z P :=
  a.focus.six_strict a.pos a.rank a.cost a.opt hp hn

theorem four (hn : 9 ≤ P.card) : 4 ≤ a.z P := by
  by_contra! ht
  have := (a.fam.count_restriction a.pos a.rank a.cost a.opt P).trans
    (at_most_eight (a.fam.remaining (card_pos.mp (by omega))) ht)
  omega

theorem pool_lt (hp : a.row a.J P) (hn : 9 ≤ P.card) : a.x a.J P < 2 :=
  a.focus.nine_pool a.pos a.rank a.cost a.opt a.cap hp hn

theorem opposite (hp : a.row a.J P) (hn : 9 ≤ P.card) :
    ∃ Q, a.row a.J Q ∧ Disjoint P Q ∧ 9 ≤ Q.card :=
  a.focus.nine_opposite a.pos a.rank a.cost a.opt a.size a.cap hp hn

theorem fifteen (hp : a.row a.J P) : P.card ≤ 15 :=
  a.focus.fifteen_bound a.pos a.rank a.cost a.opt a.size a.cap hp

theorem small (hp : a.row a.J P) : a.z P < 9/2 :=
  (row_bounds a.pos a.rank a.cost a.fam.inj a.opt (by rw [a.size];decide) a.cap hp).2.2

theorem first (hp : a.row a.J P) (hq : a.row a.J Q) (hne : P ≠ Q) :
    (P ∩ Q).card ≤ 8 := QuadDozen.eighthalf a.focus a.size hp hq hne

theorem second (hp : a.row a.J P) (h : a.row P Q) : Q.card ≤ 8 := by
  by_contra! ht
  linarith only [a.drop h,a.small hp,a.four ht]

theorem inter_price (hp : a.row A P) (hq : a.row A Q) (hne : P ≠ Q)
    (ht : (P ∩ Q).Nonempty) : a.z (P ∩ Q) ≤ a.z A - 2 := by
  have aux (B C) (hb : a.row A B) (hc : a.row A C) (hn : ¬ B ⊆ C)
      (he : (B ∩ C).Nonempty) : a.z (B ∩ C) ≤ a.z A - 2 := by
    have h : a.row B (B ∩ C) :=
      hc.tri_trace hb.sub.1 (card_pos.mpr he)
        (card_lt_card ⟨inter_subset_left, fun t => hn (t.trans inter_subset_right)⟩)
    linarith only [a.drop hb,a.drop h]
  by_cases h : P ⊆ Q
  · rw [inter_comm] at ht ⊢
    exact aux _ _ hq hp (fun t => hne (Subset.antisymm h t)) ht
  exact aux _ _ hp hq h ht

theorem meet_four (hz : a.z A < 5) (hp : a.row A P) (hq : a.row A Q) (hne : P ≠ Q) :
    (P ∩ Q).card ≤ 4 := by
  by_contra! ht
  have h := a.inter_price hp hq hne (card_pos.mp (by omega))
  linarith only [a.three ht,h,hz]

theorem meet_two (ha : A ⊆ a.J) (hz : a.z A ≤ 4) (hp : a.row A P) (hq : a.row A Q)
    (hne : P ≠ Q) : (P ∩ Q).card ≤ 2 := by
  by_contra! ht
  have h := a.inter_price hp hq hne (card_pos.mp (by omega))
  linarith only [a.two (inter_subset_left.trans (hp.sub.1.trans ha)) ht,h,hz]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
