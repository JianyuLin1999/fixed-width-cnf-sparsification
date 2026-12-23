import KeepPivotPairs

/-!
# Controlling the full loss by the pair coefficient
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

theorem fine_le (H : Graph V) (W : Finset V) (hz : ∀ v, 0 ≤ z v)
    (hq : ∀ v, 0 ≤ q v) (hw : ∀ v, 0 ≤ w v) :
    fine H W z q w ≤ layer H W z q w 2 * completion q W := by
  rw [layer_by_pivot]
  unfold fine sumOn volume
  rw [sum_mul]
  refine sum_le_sum fun Y _ => ?_
  rw [mul_assoc,mul_assoc,sum_mul]
  have ho : 0 ≤ okay H Y := by unfold okay; split <;> norm_num
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun u _ => ?_) ho) (Rounding.product_nn hz Y)
  rw [mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun P _ => ?_) (hw u)
  exact mul_le_mul_of_nonneg_left (completion_mono hq
    (sdiff_subset.trans ((filter_subset ..).trans (filter_subset ..))))
    (mul_nonneg (Rounding.product_nn hq P) (by split <;> norm_num))

theorem cubic_upper (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v) :
    gap H W z p w ≤ fine H W z (fun v => z v * p v) (fun v => w v * p v) ∧
    fine H W z (fun v => z v * p v) (fun v => w v * p v) ≤
      cubic H W z p w * completion (fun v => z v * p v) W := by
  have hq (v : V) := mul_nonneg (hz v) (hp v).1
  have hc (v : V) := mul_nonneg (hw v) (hp v).1
  rw [leading]
  exact ⟨(sandwich hb hz hp hw (fun _ => le_rfl) (free_scale hp H)).2.trans
    (fine_bound H W hz hq hc),fine_le H W hz hq hc⟩

end
end Flagship.Containers.Routing.Persistence
