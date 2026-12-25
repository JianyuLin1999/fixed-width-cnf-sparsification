import BendPaths

/-!
# Summing ordered edge charges
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

variable {A B : V → V → ℝ} {a : V → ℝ}

theorem edges_le (hw : ∀ i, 0 < w i)
    (h : ∀ i ∈ W, ∀ j ∈ adj H W i, A i j ≤ B i j) :
    edgeSum H W w A ≤ edgeSum H W w B :=
  sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (h i hi j hj) (mul_pos (hw i) (hw j)).le

theorem edges_nn (hw : ∀ i, 0 < w i) (h : ∀ i j, 0 ≤ A i j) (H : Graph V) (W : Finset V) :
    0 ≤ edgeSum H W w A :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_pos (hw i) (hw j)).le (h i j)

theorem edges_mono (ha : ∀ i, 0 < a i) (hw : ∀ i, a i ≤ w i)
    (hn : ∀ i j, 0 ≤ A i j) (h : ∀ i j, A i j ≤ B i j) :
    edgeSum H W a A ≤ edgeSum H W w B := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul (mul_le_mul (hw i) (hw j) (ha j).le ((ha i).le.trans (hw i)))
    (h i j) (hn i j) (mul_nonneg ((ha i).le.trans (hw i)) ((ha j).le.trans (hw j)))

theorem common_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i j : V) :
    0 ≤ common H W w i j :=
  sum_nonneg fun _ _ => by split <;> [exact (hw _).le; exact le_rfl]

theorem paths_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i j : V) :
    0 ≤ openPaths H W w i j :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by
    split <;> [exact le_rfl; exact (mul_pos (hw x) (hw y)).le]

theorem common_mono (h : ∀ i, a i ≤ w i) (H : Graph V) (W : Finset V) (i j : V) :
    common H W a i j ≤ common H W w i j :=
  sum_le_sum fun x _ => by split <;> [exact h x; exact le_rfl]

theorem paths_mono (ha : ∀ i, 0 < a i) (h : ∀ i, a i ≤ w i)
    (H : Graph V) (W : Finset V) (i j : V) : openPaths H W a i j ≤ openPaths H W w i j := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split
  · exact le_rfl
  exact mul_le_mul (h x) (h y) (ha y).le ((ha x).le.trans (h x))

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
