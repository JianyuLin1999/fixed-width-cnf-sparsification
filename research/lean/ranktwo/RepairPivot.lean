import RepairFault
import RepairSpill

/-!
# What one ordered edge certifies about its two sides
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

structure Pivot (H : Graph V) (w : V → ℝ) (W A B : Finset V) (L J : ℝ) : Prop where
  large : 2 ≤ L
  disj : Disjoint A B
  sub : A ∪ B ⊆ W
  left : vol w A ≤ L
  right : vol w B ≤ L
  bill : |1-vol w A| + |1-vol w B| +
    (excess H W w A + excess H W w B) + holes H w A B ≤ J

theorem pivot (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (hd : ∀ i ∈ W, deg H W w i ≤ L)
    (hi : i ∈ W) (hj : j ∈ W) :
    Pivot H w W (adj H W i) (wing H W i j) L (fault H W w i j) where
  large := hl
  disj := wing_disjoint _ _ _ _
  sub := union_subset (adj_sub H W i) (Subset.trans (wing_sub H W i j) (adj_sub H W j))
  left := hd i hi
  right := (vol_mono hw (wing_sub H W i j)).trans (hd j hj)
  bill := fault_ge hw H W i j

theorem Pivot.prices (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i) :
    |1-vol w A| + |1-vol w B| + holes H w A B ≤ J := by
  linarith only [p.bill,excess_nn hw H W A,excess_nn hw H W B]

theorem Pivot.holes_le (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i) :
    holes H w A B ≤ J := by
  linarith only [p.prices hw,abs_nonneg (1-vol w A),abs_nonneg (1-vol w B)]

theorem Pivot.nonneg (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i) :
    0 ≤ J := (holes_nn hw _ _ _).trans (p.holes_le hw)

theorem skew_cap (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : a ≤ L) (h₂ : b ≤ L) :
    a+b-2*a*b ≤ skew a b ∧ skew a b ≤ L*(|1-a|+|1-b|) := by
  unfold skew
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (le_abs_self (1-b)) ha,
      mul_le_mul_of_nonneg_left (le_abs_self (1-a)) hb]
  · linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (1-b)),
      mul_le_mul_of_nonneg_right h₂ (abs_nonneg (1-a))]

theorem Pivot.skew_le (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i) :
    skew (vol w A) (vol w B) ≤ L*J := by
  apply (skew_cap (vol_nn hw _) (vol_nn hw _) p.left p.right).2.trans
  exact mul_le_mul_of_nonneg_left (by linarith only [p.prices hw,holes_nn hw H A B])
    (by linarith only [p.large])

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
