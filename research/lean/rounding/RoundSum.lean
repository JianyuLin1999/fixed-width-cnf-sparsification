import RoundRecover

/-!
# Exchanging the order of summation for a family of sets
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem opposite (W : Finset V) (d : Finset V → Graph V) (h : ∀ X, d X ⊆ W.powerset)
    (p : V → ℝ) (g : Finset V → ℝ) :
    mean W p (fun X => ∑ T ∈ d X, g T) =
      ∑ T ∈ W.powerset, ∑ X ∈ W.powerset with T ∈ d X, weight p W X * g T := by
  simp only [sum_filter,mean,mul_sum]
  rw [sum_comm (s:=W.powerset) (t:=W.powerset)]
  apply sum_congr rfl
  intro X _
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h X)]

end
end Flagship.Containers.Routing.Rounding
