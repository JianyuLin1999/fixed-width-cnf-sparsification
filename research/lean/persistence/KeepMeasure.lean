import KeepSplit
import RoundLinear

/-!
# The distribution of minimal differences present at both observations
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def score (H : Graph V) (z p : V → ℝ) (b : Finset V → ℝ) (Y : Finset V) :=
  ∑ F ∈ live H Y, product (fun v => z v * p v) F * stay H p Y F * b F

theorem observed (H : Graph V) (z p : V → ℝ) (b : Finset V → ℝ) (Y : Finset V) :
    score H z p b Y = mean Y p (fun R =>
      ∑ F ∈ live H Y ∩ live H (Y \ R), product (fun v => z v * p v) F * b F) := by
  have eq (A B : Graph V) : A ∩ B = A.filter (fun F => F ∈ B) := by ext; simp
  simp only [score,stay,mean,mul_sum,sum_mul,eq,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => sum_congr rfl fun F _ => ?_
  by_cases ht : F ∈ live H (Y \ R) <;> simp only [ht,↓reduceIte] <;> ring

theorem distribution (hb : Based H W) (z p : V → ℝ) (h₀ : b ∅ = 0) :
    volume W z (fun Y => okay H Y * score H z p b Y) =
    volume W z (fun Z => mean (core H Z) p b * hit H p Z) := by
  refine Eq.trans ?_ ((exchange hb z (fun Z F =>
    weight p (core H Z) F * b F * hit H p Z)).trans ?_)
  · refine sum_congr rfl fun Y _ => congrArg (product z Y * ·) ?_
    by_cases hy : Legal H Y
    · apply congrArg (okay H Y * ·)
      refine sum_congr rfl fun F hf => ?_
      rw [show product (fun v => z v * p v) F = product z F * product p F from
        prod_mul_distrib, mul_assoc (product z F) (product p F), split hy hf]
      ring
    simp [okay,hy]
  refine sum_congr rfl fun Z _ => congrArg (product z Z * ·) ?_
  dsimp only
  rw [mean,sum_mul,←add_sum_erase _ _ (show ∅ ∈ (core H Z).powerset by simp)]
  simp [h₀]

end
end Flagship.Containers.Routing.Persistence
