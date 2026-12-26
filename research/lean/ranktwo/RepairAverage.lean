import RepairFault

/-!
# Counting all pivot errors by switching the root of a walk
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def bias (H : Graph V) (W : Finset V) (w : V → ℝ) (U : Finset V) :=
  ∑ i ∈ U, w i * deg H W w i * |1-deg H W w i|

def debt (H : Graph V) (W : Finset V) (w : V → ℝ) (U : Finset V) :=
  edgeSum H U w (fault H W w)

theorem bias_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W U : Finset V) :
    0 ≤ bias H W w U :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hw _).le (degree_nn hw _ _ _)) (abs_nonneg _)

theorem bias_le (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (hs : U ⊆ X) :
    bias H W w U ≤ bias H W w X :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (mul_nonneg (hw _).le (degree_nn hw _ _ _)) (abs_nonneg _)

theorem debt_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W U : Finset V) :
    0 ≤ debt H W w U := edges_nn hw (fault_nn hw H W) H U

theorem sum_excess (H : Graph V) (W : Finset V) (w : V → ℝ) :
    ∑ i ∈ W, w i * excess H W w (adj H W i) = dev H W w := by
  rw [dev,←edges_rows,edges_symm]
  simp only [edgeSum,excess,Finset.mul_sum,mul_assoc]

theorem row_excess (hw : ∀ i, 0 < w i) (hd : ∀ i ∈ W, deg H W w i ≤ L) :
    rowSum H W w (fun i => excess H W w (adj H W i)) ≤ L * dev H W w := by
  rw [←sum_excess,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_right (hd i hi)
    (mul_nonneg (hw i).le (excess_nn hw H W (adj H W i)))]

theorem debt_eq (H : Graph V) (W : Finset V) (w : V → ℝ) :
    debt H W w W = 2*dev H W w + 2*rowSum H W w (fun i => excess H W w (adj H W i)) +
    edgeSum H W w (common H W w) + edgeSum H W w (openPaths H W w) := by
  rw [dev,←edges_both,←edges_both]
  simp only [debt,edgeSum,fault,mul_add,sum_add_distrib]

theorem bias_cap (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    bias H W w W ≤ defects H W w := by
  change dev _ _ _ ≤ _
  unfold defects
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (edges_nn hw (common_nn hw H W) H W))
    (edges_nn hw (paths_nn hw H W) H W)

theorem debt_cap (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (hd : ∀ i ∈ W, deg H W w i ≤ L) :
    debt H W w W ≤ (2*L+2)*defects H W w := by
  rw [debt_eq,defects]
  have h₁ := edges_nn hw (common_nn hw H W) H W
  have h₂ := edges_nn hw (paths_nn hw H W) H W
  linarith only [row_excess hw hd,mul_le_mul_of_nonneg_right
    (show 1 ≤ 2*L+2 by linarith) (add_nonneg h₁ h₂)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
