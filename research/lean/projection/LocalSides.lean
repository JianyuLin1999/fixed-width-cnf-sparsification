import AllRectangles

/-!
# A second-moment criterion for a random bipartite constraint

A side is an arbitrary finite family of local strings. True active labels
may outnumber the retained proxy labels. Full strings have exactly m true
labels. Upper bounds can ignore activity in damaged blocks.

The tilted weight of a string pays for every absent proxy. The collision
test pays also for proxies that match a second admissible string.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {X L : Type}

structure Side (X L : Type) where
  base : Finset X
  full : Finset X
  label : X → Finset L
  proxy : X → Finset L

namespace Side
variable {P : Side X L} {q m a b ρ η : ℝ}

def norm (P : Side X L) := (P.full.card:ℝ)
def weight (P : Side X L) (q m : ℝ) (x : X) :=
  Real.exp (q*m*(m-(P.proxy x).card))
def matchWeight (P : Side X L) (q m : ℝ) (x y : X) :=
  P.weight q m x * Real.exp (q*m*hits (P.proxy x) (P.proxy y))

structure Base (P : Side X L) (m : ℝ) : Prop where
  full : P.full ⊆ P.base
  has : P.full.Nonempty
  count : ∀ x ∈ P.full, ((P.label x).card:ℝ) = m
  sub : ∀ x ∈ P.base, P.proxy x ⊆ P.label x
  cap : ∀ x ∈ P.base, ((P.proxy x).card:ℝ) ≤ m

structure Regular (P : Side X L) (q m a : ℝ) : Prop extends P.Base m where
  total : (∑ x ∈ P.base, P.weight q m x) ≤ a*P.norm
  moment : ∀ y ∈ P.base, (∑ x ∈ P.base, P.matchWeight q m x y) ≤ a*P.norm

def Covers [Fintype L] (P : Side X L) (q m b ρ η : ℝ) : Prop :=
  ∀ U, ¬thin ρ U →
    (∑ x ∈ P.base with hits (P.proxy x) U ≤ η, P.weight q m x) ≤ b*P.norm

theorem Base.norm_pos (h : P.Base m) : 0 < P.norm :=
  Nat.cast_pos.mpr (card_pos.mpr h.has)

theorem norm_nn (P : Side X L) : 0 ≤ P.norm := Nat.cast_nonneg _

theorem weight_pos (P : Side X L) (q m : ℝ) (x : X) : 0 < P.weight q m x :=
  Real.exp_pos _

theorem match_pos (P : Side X L) (q m : ℝ) (x y : X) : 0 < P.matchWeight q m x y :=
  mul_pos (weight_pos _ _ _ _) (Real.exp_pos _)

theorem regular_of_overlap (h : P.Base m) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (ht : ∀ y ∈ P.base, (∑ x ∈ P.base, P.matchWeight q m x y) ≤ a*P.norm) :
    P.Regular q m a := by
  refine ⟨h,?_,ht⟩
  obtain ⟨y,hy⟩ := h.has
  refine (sum_le_sum ?_).trans (ht y (h.full hy))
  intro x _
  exact le_mul_of_one_le_right (P.weight_pos q m x).le
    (Real.one_le_exp (mul_nonneg (mul_nonneg hq hm) (hits_nn _ _)))

end Side
end
end Robust
