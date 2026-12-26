import RateDesignVariance
import RateDesignFlow

/-!
# The increasing half of a rectangle is close to its mean
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

def predicted (W : ℝ) (A B : Finset (Site n m)) :=
  ∑ i, load W A i * ∑ j, later W B i j * (1 / m)

theorem up_centered (W : ℝ) (A B : Finset (Site n m)) :
    up W A B - predicted W A B =
      ∑ i, ∑ x : Word n m, siteWeight W A (i,x) * ∑ j, later W B i j * center (x j) := by
  rw [up_eq,predicted,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [load,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [center,mul_sub,sum_sub_distrib]

theorem up_close (hn : 0 < n) (hm : 0 < m) (hw : 0 ≤ W) (A B : Finset (Site n m)) :
    |up W A B - predicted W A B| ≤ W^2 / √n := by
  rw [up_centered]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, W / (n*(m : ℝ)^n) * (W / n) * (m : ℝ)^n * √n :=
      sum_le_sum fun i _ =>
        word_bound hm (by positivity) (by positivity) (later_bound hm hw B i)
          (fun x => siteWeight_bound hw A (i,x))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      field_simp
      rw [Real.sq_sqrt (by positivity),mul_comm]

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
