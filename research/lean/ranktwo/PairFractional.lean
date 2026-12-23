import PairDouble
import PairPacking

/-!
# The double-cover bound from a fractional packing
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

open Profile

theorem double (H : Graph V) (W : Finset V) (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) :
    survive H W w t ^ 2 ≤
      mean W w t (fun X => mean W w t (fun Y => if avoids (related H) X Y then 1 else 0)) := by
  rw [survive,mean,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (pair_sum H W hw ht) (sq_nonneg _))
  rw [sum_product]
  simp only [mean,compatibleWeight,mul_sum]
  apply sum_le_sum
  intro X _
  apply sum_le_sum
  intro Y _
  exact le_of_eq (by ring)

theorem fractional (hw : ∀ i, 0 < w i) (ht : 0 < t)
    {f : V → V → ℝ} (hf : Capacity.Feasible W W w w (cap H w) f) :
    survive H W w t ≤ Real.exp (-(rateCurve 2 t * (Capacity.value W W f / 2))) := by
  have hc' : cap H w = (fun i j => if related H i j then w i * w j else 0) := by
    funext i j
    unfold cap related
    by_cases h : ({i,j} : Finset V) ∈ H <;> simp [h]
  rw [hc'] at hf
  have hh := (double H W hw ht.le).trans
    (product_bound (p:=related H) ht (fun i _ => hw i) (fun j _ => hw j) hf)
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [pow_two (Real.exp _),←Real.exp_add,show -(rateCurve 2 t * (Capacity.value W W f / 2)) +
    -(rateCurve 2 t * (Capacity.value W W f / 2)) =
    -(rateCurve 2 t * Capacity.value W W f) by ring]
  exact hh

end
end Flagship.Containers.Routing.Pair
