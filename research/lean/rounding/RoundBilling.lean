import RoundRoll
import RoundLinear

/-!
# Expected cost of projected tests and uncovered demands
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def fee (k n : ℕ) := Real.exp (-(time k * ((n:ℝ) - 1/2)))

def bill (A : Graph V) (b : Finset V → ℝ) (q : V → ℝ) (W X : Finset V) (G : Graph V) :=
  (∑ S ∈ A, product q (S \ X) * if S ∈ G then 1 else 0) +
  ∑ T ∈ demands A b W X, product q T * if Disjoint G (batch A X T) then 1 else 0

def tickets (A : Graph V) (b : Finset V → ℝ) (q : V → ℝ) (k : ℕ) (X : Finset V) :=
  ∑ S ∈ A, (time k * b S) * product q (S \ X)

def toll (A : Graph V) (b : Finset V → ℝ) (q : V → ℝ) (k : ℕ) (W X : Finset V) :=
  ∑ T ∈ demands A b W X, product q T * fee k T.card

theorem budget (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (hb : ∀ S, 0 ≤ b S)
    (A : Graph V) (W X : Finset V) :
    ∃ G ⊆ A, bill A b q W X G ≤ tickets A b q k X + toll A b q k W X := by
  obtain ⟨G,hg,hh⟩ := below_mean A (roll_valid hk hb) (bill A b q W X)
  refine ⟨G,mem_powerset.mp hg,hh.trans ?_⟩
  unfold bill tickets toll
  rw [both,linear,linear]
  apply add_le_add
  · apply sum_le_sum
    intro S hs
    rw [times,selected _ hs,mul_comm (time k * b S)]
    exact mul_le_mul_of_nonneg_left (roll_le ..) (product_nn hq _)
  apply sum_le_sum
  intro T ht
  rw [times,no_hit]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (keeper ht).2.2.1.2 (time_nn hk)))) (product_nn hq _)

end
end Flagship.Containers.Routing.Rounding
