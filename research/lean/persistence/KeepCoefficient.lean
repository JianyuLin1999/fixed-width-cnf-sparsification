import KeepScale

/-!
# The coefficient of order three counts repairs of size two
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

def pairs (H : Graph V) (Z : Finset V) :=
  (repairs H Z).filter fun R => R.card = 2

def cubic (H : Graph V) (W : Finset V) (z h w : V → ℝ) :=
  volume W z fun Z => charge (fun v => w v * h v) (core H Z) *
    ∑ R ∈ pairs H Z, product h R

theorem pairs_eq (hz : ¬Legal H Z) :
    pairs H Z = (failures H Z).filter fun R => R.card = 2 := by
  ext R
  simp only [pairs,mem_filter,failures,mem_powerset]
  exact ⟨fun h => ⟨⟨(repair_iff.mp h.1).1,(repair_iff.mp h.1).2.1⟩,h.2⟩,
    fun h => ⟨repair_two hz h.1.1 h.2 h.1.2,h.2⟩⟩

theorem scaled_zero (H : Graph V) (W : Finset V) (z h w : V → ℝ) :
    scaled H W z h w 0 = cubic H W z h w := by
  rw [scaled,cubic]
  refine sum_congr rfl fun Z _ => ?_
  by_cases hc : (core H Z).Nonempty
  · obtain ⟨u,hu⟩ := hc
    have hz := (mem_filter.mp hu).2.1
    simp only [pairs_eq hz,sum_filter,zero_mul,sub_zero,prod_const_one,mul_one]
    apply congrArg (product z Z * ·)
    apply congrArg (charge (fun v => w v * h v) (core H Z) * ·)
    refine sum_congr rfl fun R hr => ?_
    by_cases he : R.card = 2
    · simp [he]
    have hl := failure_size hz hr
    simp [he,zero_pow (show R.card - 2 ≠ 0 by omega)]
  simp [charge,not_nonempty_iff_eq_empty.mp hc]

theorem continuous_scaled (H : Graph V) (W : Finset V) (z h w : V → ℝ) :
    Continuous (scaled H W z h w) := by
  unfold scaled volume
  fun_prop

end
end Flagship.Containers.Routing.Persistence
