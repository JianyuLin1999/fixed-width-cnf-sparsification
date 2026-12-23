import PairCharges
import CapacityBest

/-!
# Summing a fractional transportation plan on the diagonal
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {I J : Type*} {L : Finset I} {R : Finset J}
variable {a : I → ℝ} {b c : J → ℝ} {u : I → J → ℝ} {p : I → J → Prop} {t : ℝ}

theorem column_loss {y z : ℝ} (ht : 0 < t) (hy : 0 < y) (hz : 0 ≤ z) (hc : z ≤ y) :
    rateCurve 2 t * z ≤ y * F (t*z/y) t := by
  have h := chord (y:=t) ht.le (div_nonneg hz hy.le) ((div_le_one hy).mpr hc)
  rw [diagonal,←mul_div_assoc t z y,symm t (t*z/y)] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hy.le)
  exact le_of_eq (by field_simp)

theorem diagonal_sum {f : I → J → ℝ} (ht : 0 < t) (hb : ∀ j ∈ R, 0 < b j)
    (hf : ∀ i ∈ L, ∀ j ∈ R, 0 ≤ f i j) (hc : ∀ j ∈ R, ∑ i ∈ L, f i j ≤ b j) :
    rateCurve 2 t * Capacity.value L R f ≤
      ∑ j ∈ R, b j * F (∑ i ∈ L, t*f i j / b j) t := by
  unfold Capacity.value
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [←sum_div,←mul_sum]
  exact column_loss ht (hb j hj) (sum_nonneg fun i hi => hf i hi j hj) (hc j hj)

end
end Flagship.Containers.Routing.Pair
