import RateDesignDiagonal
import RateDesignPenalty

/-!
# Uniform rectangle discrepancy of the finite design
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

theorem discrepancy (hn : 0 < n) (hm : 0 < m) (hw : 0 ≤ W)
    (A B : Finset (Site n m)) :
    |links (network n m) (mass n m W) A B -
      vol (mass n m W) A * vol (mass n m W) B / m| ≤ 3 * W^2 / √n := by
  rw [total_up,←predicted_sum]
  have ha := abs_le.mp (up_close hn hm hw A B)
  have hb := abs_le.mp (up_close hn hm hw B A)
  have hc := abs_le.mp (diagonal_le hn hm hw A B)
  rw [abs_le,mul_div_assoc]
  constructor <;> linarith only [ha,hb,hc]

theorem flat (hn : 0 < n) (hm : 0 < m) (hw : 0 ≤ W) :
    Flat (network n m) (mass n m W) m (3 * W^2 / √n) :=
  discrepancy hn hm hw

theorem loopless (n m : ℕ) : Loopless (network n m) := by
  intro x h
  have he : {x,x} ∈ network n m := by simpa using h
  simpa [arc] using (edge_iff _ _).mp he

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
