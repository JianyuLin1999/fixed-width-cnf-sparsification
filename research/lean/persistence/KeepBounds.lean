import KeepLocal

/-!
# Nonasymptotic upper and lower bounds on the persistence defect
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

theorem sandwich (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p)
    (hw : ∀ v, 0 ≤ w v) (hq : ∀ v, 0 ≤ q v) (ha : admissible H p q) :
    fanSum H W z (fun v => z v * q v) (fun v => w v * p v) ≤ gap H W z p w ∧
    gap H W z p w ≤ fanSum H W z (fun v => z v * p v) (fun v => w v * p v) := by
  rw [fan_eq,fan_eq,loss hb]
  have hn (Z : Finset V) : 0 ≤ charge (fun v => w v * p v) (core H Z) :=
    sum_nonneg fun v _ => mul_nonneg (hw v) (hp v).1
  constructor
  · refine sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left ?_ (Rounding.product_nn hz Z)
    by_cases hc : (core H Z).Nonempty
    · simp only [miss_eq]
      exact mul_le_mul_of_nonneg_left (Transversal.chance_lb hp hq (local_bound hc ha) _)
        (hn Z)
    simp [not_nonempty_iff_eq_empty.mp hc,charge]
  refine sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left ?_ (Rounding.product_nn hz Z)
  simp only [miss_eq]
  exact mul_le_mul_of_nonneg_left (Transversal.chance_ub hp _ _) (hn Z)

theorem rank (hb : Based H W) (hr : ∀ E ∈ H, E.card ≤ k + 1)
    (hz : ∀ v, 0 ≤ z v) (hd : 0 ≤ d) (hd' : d ≤ 1) (hw : ∀ v, 0 ≤ w v) :
    fanSum H W z (fun v => z v * Transversal.activity d k) (fun v => w v * d)
      ≤ gap H W z (fun _ => d) w ∧
    gap H W z (fun _ => d) w ≤ fanSum H W z (fun v => z v * d) (fun v => w v * d) :=
  sandwich hb hz (fun _ => ⟨hd,hd'⟩) hw (fun _ => Transversal.activity_nn hd hd' k)
    (activity_bound hr hd')

theorem graph (hb : Based H W) (hr : ∀ E ∈ H, E.card ≤ 2)
    (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v) :
    gap H W z p w = fanSum H W z (fun v => z v * p v) (fun v => w v * p v) := by
  have h := sandwich hb hz hp hw (fun v => (hp v).1) (exact_one hr p)
  exact le_antisymm h.2 h.1

end
end Flagship.Containers.Routing.Persistence
