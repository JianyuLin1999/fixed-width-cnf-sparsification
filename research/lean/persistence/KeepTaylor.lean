import KeepElementary
import Mathlib.Data.Nat.Choose.Cast

/-!
# Bounding the completion factor by a second-order exponential remainder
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

def envelope (t : ℝ) := 2 * (Real.exp t - 1 - t) / t^2

omit [DecidableEq V] in
theorem completion_group (q : V → ℝ) (W : Finset V) :
    completion q W =
      ∑ j ∈ range (W.card+1), elementary q W j / ((j+2).choose 2:ℝ) := by
  rw [completion,sum_powerset]
  refine sum_congr rfl fun j _ => ?_
  rw [elementary,sum_div]
  exact sum_congr rfl fun S hs => by rw [(mem_powersetCard.mp hs).2]

omit [DecidableEq V] in
theorem completion_term (hq : ∀ v, 0 ≤ q v) (ht : charge q W = t) (j : ℕ) :
    elementary q W j / ((j+2).choose 2:ℝ) * t^2 ≤
    2 * (t^(j+2) / ((j+2).factorial:ℝ)) := by
  have hf : 0 < (j.factorial:ℝ) := by positivity
  have hh : elementary q W j ≤ t^j / (j.factorial:ℝ) := by
    rw [le_div_iff₀ hf,←ht]
    exact elementary_bound hq _ _
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hh (by positivity)) (sq_nonneg t)) (le_of_eq ?_)
  have he : ((j+2).choose 2:ℝ) = ((j:ℝ)+2) * (j+1) / 2 := by
    rw [Nat.cast_choose_two ℝ]
    push_cast
    ring
  rw [he,Nat.factorial_succ,Nat.factorial_succ,pow_add]
  push_cast
  field_simp
  ring

end
end Flagship.Containers.Routing.Persistence
