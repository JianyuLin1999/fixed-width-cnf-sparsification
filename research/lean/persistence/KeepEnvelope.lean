import KeepTaylor

/-!
# A universal upper bound at fixed total weight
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

omit [DecidableEq V] in
theorem completion_bound (hq : ∀ v, 0 ≤ q v) (ht : charge q W = t) (ht₀ : 0 < t) :
    completion q W ≤ envelope t := by
  rw [envelope,le_div_iff₀ (by positivity : 0 < t^2),completion_group,sum_mul]
  refine le_trans (sum_le_sum fun j _ => completion_term hq ht j) ?_
  rw [←mul_sum]
  have hh := Real.sum_le_exp_of_nonneg ht₀.le (2+(W.card+1))
  rw [sum_range_add] at hh
  norm_num [sum_range_succ, Nat.add_comm 2] at hh
  rw [sum_range_succ]
  linarith only [hh]

theorem total_upper (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v)
    (ht : charge (fun v => z v * p v) W = t) (ht₀ : 0 < t) :
    gap H W z p w ≤ cubic H W z p w * envelope t := by
  have hh := cubic_upper hb hz hp hw
  exact (hh.1.trans hh.2).trans (mul_le_mul_of_nonneg_left
    (completion_bound (fun v => mul_nonneg (hz v) (hp v).1) ht ht₀)
      (cubic_nn _ _ hz (fun v => (hp v).1) hw))

end
end Flagship.Containers.Routing.Persistence
