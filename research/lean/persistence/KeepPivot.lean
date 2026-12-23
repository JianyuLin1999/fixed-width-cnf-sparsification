import KeepLinear

/-!
# Separate prices for the petal attached to each pivotal point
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

def unitAt (w : V → ℝ) (u v : V) := if v = u then w v else 0

theorem unit_charge (w : V → ℝ) (S : Finset V) (u : V) :
    charge (unitAt w u) S = if u ∈ S then w u else 0 := by
  simp [charge,unitAt]

theorem exact_at (hl : linear H) (ht : balanced H p q u) (W : Finset V) (z w : V → ℝ) :
    fanSum H W z (fun v => z v * q v) (unitAt w u) =
    volume W z fun Z => charge (unitAt w u) (core H Z) * miss H p Z := by
  rw [fan_eq]
  refine sum_congr rfl fun Z _ => ?_
  by_cases hu : u ∈ core H Z
  · simp only [miss_exact hl hu ht]
  simp [unit_charge,hu]

theorem by_vertex (hb : Based H W) (hl : linear H) {g : V → V → ℝ}
    (ht : ∀ u, balanced H p (g u) u) (z w : V → ℝ) :
    gap H W z p w = ∑ u ∈ W, fanSum H W z (fun v => z v * g u v)
      (unitAt (fun v => w v * p v) u) := by
  rw [loss hb]
  simp only [exact_at hl (ht _),volume,unit_charge]
  rw [sum_comm]
  refine sum_congr rfl fun Z hz => ?_
  rw [←mul_sum,←sum_mul,←sum_filter]
  have he : W.filter (fun v => v ∈ core H Z) = core H Z := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp fun hv => mem_powerset.mp hz (core_sub _ _ hv))
  rw [he,charge]

end
end Flagship.Containers.Routing.Persistence
