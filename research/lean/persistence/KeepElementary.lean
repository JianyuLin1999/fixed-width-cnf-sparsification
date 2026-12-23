import KeepGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Elementary symmetric sums at fixed total weight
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

def elementary (q : V → ℝ) (W : Finset V) (m : ℕ) :=
  ∑ S ∈ W.powersetCard m, product q S

theorem elementary_insert (q : V → ℝ) (hv : v ∉ W) (m : ℕ) :
    elementary q (insert v W) (m+1) = elementary q W (m+1) + q v * elementary q W m := by
  simp only [elementary,powersetCard_eq_filter,sum_filter,sum_powerset_insert hv,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun S hs => ?_)
  have hn : v ∉ S := fun h => hv (mem_powerset.mp hs h)
  simp [card_insert_of_notMem hn,product,prod_insert hn,mul_ite]

theorem binomial_linear (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x^(m+1) + (m+1:ℝ) * y * x^m ≤ (x+y)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (x+y) (m+1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (add_nonneg hx hy))
    push_cast
    rw [pow_succ x (m+1),pow_succ x m]
    nlinarith [show 0 ≤ (m+1:ℝ) * y^2 * x^m by positivity]

omit [DecidableEq V] in
theorem elementary_bound (hq : ∀ v, 0 ≤ q v) (W : Finset V) (m : ℕ) :
    elementary q W m * (m.factorial:ℝ) ≤ (charge q W)^m := by
  classical
  induction W using Finset.induction_on generalizing m with
  | empty => cases m <;> simp [elementary,charge,product,powersetCard_eq_filter,sum_filter]
  | @insert v W hv ih =>
    cases m with
    | zero => simp [elementary,product]
    | succ m =>
      have hn : 0 ≤ charge q W := sum_nonneg fun i _ => hq i
      rw [elementary_insert q hv,add_mul,show charge q (insert v W) = charge q W + q v by
        rw [charge,charge,sum_insert hv,add_comm]]
      refine le_trans (add_le_add (ih (m+1)) ?_) (binomial_linear hn (hq v) m)
      rw [Nat.factorial_succ]
      push_cast
      convert mul_le_mul_of_nonneg_left (ih m) (mul_nonneg
        (show (0:ℝ) ≤ m+1 by positivity) (hq v)) using 1
      ring

end
end Flagship.Containers.Routing.Persistence
