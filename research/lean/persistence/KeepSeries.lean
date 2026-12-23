import KeepCorrespondence

/-!
# Two expressions for the weighted sum of blocked insertions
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

def transform (H : Graph V) (W : Finset V) (z w : V → ℝ) (b : Finset V → ℝ) :=
  volume W z fun Y => ∑ R ∈ W.powerset, if Legal H Y ∧ fan H W Y R
    then b R * charge w (pivots H Y R) else 0

theorem fan_row (hw : Z ⊆ W) (H : Graph V) (z w : V → ℝ) (b : Finset V → ℝ) :
    (∑ R ∈ W.powerset, b R * (if ¬Legal H Z ∧ R ∈ repairs H Z then
      product z Z * charge w (core H Z) else 0)) =
    product z Z * (charge w (core H Z) *
      ∑ R ∈ repairs H Z, b R) := by
  by_cases h : Legal H Z
  · have hh : core H Z = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hv =>
      (mem_filter.mp hv).2.1 h
    simp [h,hh,charge]
  have he : (W.powerset.filter fun R => R ∈ repairs H Z) = repairs H Z := by
    ext R
    exact mem_filter.trans (and_iff_right_of_imp fun hr =>
      mem_powerset.mpr ((repair_sub hr).trans hw))
  simp only [h,not_false_eq_true,true_and,mul_ite,mul_zero,←sum_filter,he]
  rw [←sum_mul]
  ring

theorem transform_eq (H : Graph V) (W : Finset V) (z w : V → ℝ) (b : Finset V → ℝ) :
    transform H W z w (fun R => product z R * b R) = volume W z fun Z =>
      charge w (core H Z) * ∑ R ∈ repairs H Z, b R := by
  unfold transform volume
  simp only [mul_sum]
  rw [sum_comm]
  refine Eq.trans (b:=∑ R ∈ W.powerset, b R * ∑ Z ∈ W.powerset,
    if ¬Legal H Z ∧ R ∈ repairs H Z then product z Z * charge w (core H Z) else 0) ?_ ?_
  · refine sum_congr rfl fun R _ => ?_
    rw [←switch,mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    split <;> ring
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Z hz => ?_
  simpa only [mul_sum] using fan_row (mem_powerset.mp hz) H z w b

def fanSum (H : Graph V) (W : Finset V) (z q w : V → ℝ) :=
  transform H W z w (product q)

theorem fan_eq (H : Graph V) (W : Finset V) (z q w : V → ℝ) :
    fanSum H W z (fun v => z v * q v) w = volume W z fun Z =>
      charge w (core H Z) * Transversal.termWeight (residual H Z) (spare H Z) q := by
  have he : product (fun v => z v * q v) = fun R => product z R * product q R :=
    funext fun R => prod_mul_distrib
  rw [fanSum,he]
  exact transform_eq H W z w (product q)

end
end Flagship.Containers.Routing.Persistence
