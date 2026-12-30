import SixInject

/-!
# Orienting the axes at an arbitrary word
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

def anti (w : Word) : Word := univ \ w
def turn (w : Word) (d : Fin 4) : Word := if d ∈ w then w.erase d else insert d w

@[simp] theorem anti_mem {w : Word} {d : Fin 4} : d ∈ anti w ↔ d ∉ w := by simp [anti]
@[simp] theorem turn_here {w : Word} {d : Fin 4} : d ∈ turn w d ↔ d ∉ w := by
  unfold turn;split <;> simp_all
theorem turn_there {w : Word} {d e : Fin 4} (hne : e ≠ d) :
    e ∈ turn w d ↔ e ∈ w := by
  unfold turn;split <;> simp [hne]

theorem region_eq {M : Fin 4 → Finset I} {x y : Word} {d : Fin 4}
    (h : d ∈ x ↔ d ∈ y) : region P M x d = region P M y d := by simp [region,h]

namespace Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Axes P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem opposite (x : Word) (d : Fin 4) : region P M (anti x) d = P \ region P M x d := by
  by_cases h : d ∈ x <;> simp [region,anti,h,Finset.sdiff_sdiff_eq_self (c.sub d)]

theorem different (h : d ≠ e) (x y : Word) : region P M x d ≠ region P M y e := by
  unfold region
  split <;> split
  · exact c.inj.ne h
  · exact c.distinct _ _
  · exact (c.distinct _ _).symm
  intro ht
  have hu := congrArg (fun S => P \ S) ht
  rw [Finset.sdiff_sdiff_eq_self (c.sub _),Finset.sdiff_sdiff_eq_self (c.sub _)] at hu
  exact h (c.inj hu)

theorem through_side (hh : H ∈ a.sides P) (hi : i ∈ H) :
    ∃ d, H = region P M (word M i) d := by
  obtain ⟨d,h|h⟩ := c.cover _ hh
  · exact ⟨d,by subst H; simp [region,hi]⟩
  subst H
  exact ⟨d,by simp [region,(mem_sdiff.mp hi).2]⟩

omit c [DecidableEq V] in
theorem locate (hi : i ∈ P) (d : Fin 4) : i ∈ region P M (word M i) d :=
  (in_region hi).mpr Iff.rfl

end Axes

/-! ## One or two missing words -/

structure Near (P : Finset I) (M : Fin 4 → Finset I) : Prop extends a.Axes P M where
  low : 14 ≤ P.card

open Axes
namespace Near
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Near P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem missing : (holes P M).card ≤ 2 := by
  rw [c.holes_size]
  have := c.low
  omega

theorem six (hh : H ∈ a.sides P) : 6 ≤ H.card := by
  have := a.fits c.wide.host (a.mem_sides.mp hh).1 (a.mem_sides.mp hh).2
  have := c.low
  omega

theorem other_card (hh : H ∈ a.sides P) (he : H.card = 6) :
    P.card = 14 ∧ (P \ H).card = 8 := by
  have h := a.second c.wide.host (a.mem_sides.mp (c.wide.opp hh)).1
  rw [card_sdiff_of_subset (a.mem_sides.mp hh).1.sub.1] at h ⊢
  have := c.low
  omega

theorem balanced (he : P.card = 14) :
    ∃ H ∈ a.sides P, H.card = 7 ∧ (P \ H).card = 7 := by
  obtain ⟨x,y,hne,ht⟩ := card_eq_two.mp (show (holes P M).card = 2 by rw [c.holes_size,he])
  obtain ⟨d,h⟩ := not_forall.mp
    (show ¬(∀ d, d ∈ x ↔ d ∈ y) from fun h => hne (Finset.ext h))
  have hx := c.absent_count d
  rw [ht] at hx
  have hu : (({x,y}: Finset Word).filter fun w => d ∈ w).card = 1 := by
    by_cases h' : d ∈ x
    · have hn : d ∉ y := fun h'' => h (iff_of_true h' h'')
      simp [filter_insert,filter_singleton,h',hn]
    have hn : d ∈ y := by tauto
    simp [filter_insert,filter_singleton,h',hn]
  rw [hu] at hx
  refine ⟨M d,c.mem d,by omega,?_⟩
  rw [card_sdiff_of_subset (c.sub d),he]
  omega

theorem common (hh : H ∈ a.sides P) (hg : G ∈ a.sides P) (hne : H ≠ G)
    (hc : 3 ≤ (H ∩ G).card) : 7 ≤ H.card ∨ 7 ≤ G.card := by
  by_contra! hn
  have h := c.six hh
  have g := c.six hg
  obtain ⟨hp,h₁⟩ := c.other_card hh (by omega)
  have h₂ := (c.other_card hg (by omega)).2
  have hs := (a.mem_sides.mp hh).1.sub.1
  have ht := (a.mem_sides.mp hg).1.sub.1
  have e : P \ H ≠ P \ G := fun h => hne (by
    rw [← Finset.sdiff_sdiff_eq_self hs,h,Finset.sdiff_sdiff_eq_self ht])
  have hu := a.meet_four c.wide.five (a.mem_sides.mp (c.wide.opp hh)).1
    (a.mem_sides.mp (c.wide.opp hg)).1 e
  have h₃ : (P \ H) ∩ (P \ G) = P \ (H ∪ G) := by ext; simp;tauto
  rw [h₃,card_sdiff_of_subset (union_subset hs ht)] at hu
  have := card_union_add_card_inter H G
  omega

end Near

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
