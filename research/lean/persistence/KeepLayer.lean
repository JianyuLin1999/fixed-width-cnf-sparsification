import KeepSeries

/-!
# The contribution from replacing a single point by a given number of blocked points
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def layer (H : Graph V) (W : Finset V) (z q w : V → ℝ) (m : ℕ) :=
  transform H W z w fun R => if R.card = m then product q R else 0

theorem layer_eq (H : Graph V) (W : Finset V) (z q w : V → ℝ) (m : ℕ) :
    layer H W z (fun v => z v * q v) w m = volume W z fun Z =>
      charge w (core H Z) * ∑ R ∈ (repairs H Z).filter (fun R => R.card = m), product q R := by
  have eq : (fun R : Finset V => if R.card = m then product (fun v => z v * q v) R else 0) =
      (fun R => product z R * if R.card = m then product q R else 0) := by
    funext R
    simp [product,prod_mul_distrib,mul_ite]
  rw [layer,eq,transform_eq]
  simp only [sum_filter]

theorem layer_le (H : Graph V) (W : Finset V) (hz : ∀ v, 0 ≤ z v)
    (hq : ∀ v, 0 ≤ q v) (hw : ∀ v, 0 ≤ w v) (m : ℕ) :
    layer H W z q w m ≤ fanSum H W z q w := by
  refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left ?_ (Rounding.product_nn hz Y)
  refine sum_le_sum fun R _ => ?_
  split
  · apply mul_le_mul_of_nonneg_right _ (show 0 ≤ charge w (pivots H Y R) from
      sum_nonneg fun v _ => hw v)
    dsimp only
    split
    · exact le_rfl
    exact Rounding.product_nn hq R
  exact le_rfl

theorem layer_scale (H : Graph V) (W : Finset V) (z q w : V → ℝ) (a d : ℝ) (m : ℕ) :
    layer H W z (fun v => q v * a) (fun v => w v * d) m =
    a^m * d * layer H W z q w m := by
  have he (S : Finset V) : charge (fun v => w v * d) S = charge w S * d := by
    simp [charge,sum_mul]
  unfold layer transform volume
  simp only [mul_sum,he]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun R _ => ?_
  by_cases h₀ : R.card = m
  · simp only [h₀,↓reduceIte,product,prod_mul_distrib,prod_const]
    split <;> ring
  simp [h₀]

end
end Flagship.Containers.Routing.Persistence
