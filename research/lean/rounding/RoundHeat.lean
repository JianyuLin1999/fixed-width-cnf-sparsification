import RoundHot
import RoundMeans

/-!
# Fractional charges for the singletons
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def singletonBill (A : Graph V) (b : Finset V → ℝ) (q : V → ℝ) (X : Finset V) :=
  ∑ S ∈ A, (4*b S*(∑ v ∈ S, q v)) * if S ⊆ X then 1 else 0

theorem split_price (hq : ∀ v, 0 ≤ q v) (h : 0 ≤ b S) (P X : Finset V) :
    ∑ v ∈ P, 4*q v*(if S ⊆ X ∧ v ∈ S then b S else 0) ≤
      (4*b S*(∑ v ∈ S, q v)) * if S ⊆ X then 1 else 0 := by
  by_cases hs : S ⊆ X
  · simp only [hs,true_and,mul_ite,mul_zero,ite_true,mul_one]
    rw [←sum_filter,mul_sum]
    calc
      _ ≤ ∑ v ∈ S, 4*q v*b S :=
        sum_le_sum_of_subset_of_nonneg (fun _ hv => (mem_filter.mp hv).2)
          fun v _ _ => by have := hq v; positivity
      _ = _ := sum_congr rfl fun _ _ => by ring
  simp [hs]

theorem heating (hq : ∀ v, 0 ≤ q v) (hb : ∀ S ∈ A, 0 ≤ b S) (X : Finset V) :
    ∑ v ∈ hot A b X, q v ≤ singletonBill A b q X := by
  calc
    _ ≤ ∑ v ∈ hot A b X, 4*q v*heat A b X v := by
      refine sum_le_sum fun v hv => ?_
      have h : 1/4 ≤ heat A b X v := (mem_filter.mp hv).2
      nlinarith [hq v]
    _ ≤ _ := by
      simp only [heat,mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun S h => split_price hq (hb S h) _ _

end
end Flagship.Containers.Routing.Rounding
