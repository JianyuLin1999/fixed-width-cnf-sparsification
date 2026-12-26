import RepairHoles
import BendInteger

/-!
# A cost for an ordered pivot edge in the original graph
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

def excess (H : Graph V) (W : Finset V) (w : V → ℝ) (A : Finset V) :=
  ∑ i ∈ A, w i * |1-deg H W w i|

def fault (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :=
  (|1-deg H W w i|+|1-deg H W w j|) +
  (excess H W w (adj H W i)+excess H W w (adj H W j)) +
  common H W w i j + openPaths H W w i j

def wing (H : Graph V) (W : Finset V) (i j : V) := adj H W j \ adj H W i

theorem wing_sub (H : Graph V) (W : Finset V) (i j : V) :
    wing H W i j ⊆ adj H W j := sdiff_subset

theorem wing_disjoint (H : Graph V) (W : Finset V) (i j : V) :
    Disjoint (adj H W i) (wing H W i j) := disjoint_sdiff_self_right

theorem wing_vol (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :
    vol w (wing H W i j) + common H W w i j = deg H W w j := by
  rw [common_vol]
  have hh : adj H W j \ (adj H W j ∩ adj H W i) = wing H W i j := by
    ext v
    simp only [wing,mem_sdiff,mem_inter]
    tauto
  rw [←hh]
  exact vol_sub inter_subset_left _

theorem excess_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W A : Finset V) :
    0 ≤ excess H W w A :=
  sum_nonneg fun _ _ => mul_nonneg (hw _).le (abs_nonneg _)

theorem excess_le (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (hs : A ⊆ B) :
    excess H W w A ≤ excess H W w B :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg (hw _).le (abs_nonneg _)

theorem fault_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i j : V) :
    0 ≤ fault H W w i j :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_nonneg (excess_nn hw _ _ _) (excess_nn hw _ _ _))) (common_nn hw _ _ _ _))
    (paths_nn hw _ _ _ _)

theorem fault_ge (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i j : V) :
    |1-vol w (adj H W i)| + |1-vol w (wing H W i j)| +
      (excess H W w (adj H W i) + excess H W w (wing H W i j)) +
      holes H w (adj H W i) (wing H W i j) ≤ fault H W w i j := by
  have hb : |1-vol w (wing H W i j)| ≤ |1-deg H W w j|+common H W w i j := by
    have h : 1-vol w (wing H W i j) = 1-deg H W w j+common H W w i j := by
      linarith only [wing_vol H W w i j]
    rw [h]
    simpa only [abs_of_nonneg (common_nn hw H W i j)] using
      abs_add_le (1-deg H W w j) (common H W w i j)
  rw [fault,paths_holes,show vol w (adj H W i) = deg H W w i from rfl]
  linarith only [hb,excess_le hw H W (wing_sub H W i j),
    holes_mono hw H (show adj H W i ⊆ adj H W i from Subset.rfl) (wing_sub H W i j)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
