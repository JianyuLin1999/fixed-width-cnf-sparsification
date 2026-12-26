import RepairAverage

/-!
# Budget released by removing the rows of an induced subgraph
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def rowBill (H : Graph V) (W : Finset V) (w : V → ℝ) (U : Finset V) (i : V) :=
  ∑ j ∈ adj H U i, w i*w j*fault H W w i j

theorem rowBill_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W U : Finset V) (i : V) :
    0 ≤ rowBill H W w U i :=
  sum_nonneg fun _ _ => mul_nonneg (mul_pos (hw i) (hw _)).le (fault_nn hw _ _ _ _)

theorem rowBill_mono (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V)
    (hs : X ⊆ U) (i : V) : rowBill H W w X i ≤ rowBill H W w U i := by
  have ht : adj H X i ⊆ adj H U i := by
    rw [←adj_part H hs]
    exact inter_subset_left
  exact sum_le_sum_of_subset_of_nonneg ht fun j _ _ =>
    mul_nonneg (mul_pos (hw i) (hw j)).le (fault_nn hw _ _ _ _)

theorem debt_rows (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (hs : D ⊆ U) :
    debt H W w (U \ D) + (∑ i ∈ D, rowBill H W w U i) ≤ debt H W w U := by
  change _ ≤ ∑ i ∈ U, rowBill H W w U i
  rw [←sum_sdiff hs (f:=rowBill H W w U)]
  exact add_le_add (sum_le_sum fun i _ => rowBill_mono hw H W sdiff_subset i) le_rfl

theorem debt_sub (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (hs : D ⊆ U) :
    debt H W w (U \ D) ≤ debt H W w U :=
  le_of_add_le_of_nonneg_left (debt_rows hw H W hs)
    (sum_nonneg fun _ _ => rowBill_nn hw _ _ _ _)

def Cheap (H : Graph V) (W : Finset V) (w : V → ℝ) (U : Finset V) (J : ℝ) :=
  ∀ i ∈ U, ∀ j ∈ adj H U i, J ≤ fault H W w i j

theorem Cheap.bill (hm : Cheap H W w U J) (hw : ∀ i, 0 < w i) (hs : D ⊆ U) :
    J * links H w D U ≤ ∑ i ∈ D, rowBill H W w U i := by
  rw [links,crossCost,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [deg,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_comm J]
  exact mul_le_mul_of_nonneg_left (hm i (hs hi) j hj) (mul_pos (hw i) (hw j)).le

theorem Cheap.clear (hm : Cheap H W w U (1/100)) (hw : ∀ i, 0 < w i) :
    links H w U U ≤ 100*debt H W w U := by
  have h : 1/100 * links H w U U ≤ debt H W w U := hm.bill hw Subset.rfl
  linarith only [h]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
