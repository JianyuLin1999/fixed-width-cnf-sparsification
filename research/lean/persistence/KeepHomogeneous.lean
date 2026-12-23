import KeepDerivative

/-!
# The equality and third-order limit in the conditional probability space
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

open Filter Topology

theorem homogeneous_iff (hb : Based H W) (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1) :
    persistence H W a d = odds a * d * deriv (fun t => Routing.loss (odds t) H W) a
      ↔ matroidal H W := by
  have hz : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  rw [eq_comm,←sub_eq_zero,normalized hb ha,div_eq_zero_iff]
  exact (or_iff_left (partition_pos hb ha).ne').trans
    (gap_zero hb (fun _ => hz) (fun _ => ⟨hd.le,hd'⟩) (fun _ => hd)
      (fun _ => zero_lt_one))

theorem homogeneous_limit (hb : Based H W) (ha : 0 < a) :
    Tendsto (fun d : ℝ =>
      (odds a * d * deriv (fun t => Routing.loss (odds t) H W) a - persistence H W a d) / d^3)
       (𝓝[≠] 0) (𝓝 (layer H W (fun _ => odds a) (fun _ => odds a) (fun _ => 1) 2 /
         partition H W a)) := by
  have ht := (uniform_cubic hb (fun _ => odds a) (fun _ => 1)).div_const (partition H W a)
  refine ht.congr' (Filter.Eventually.of_forall fun d => ?_)
  dsimp only
  rw [normalized hb ha,div_right_comm]

end
end Flagship.Containers.Routing.Persistence
