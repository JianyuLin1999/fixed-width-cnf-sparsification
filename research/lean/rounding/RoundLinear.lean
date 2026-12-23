import RoundProduct

/-!
# Basic rules for expectations
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

variable {D' : Type*} {I : Finset D'} {g h : Finset V → ℝ}

theorem linear (W : Finset V) (p : V → ℝ) (f : D' → Finset V → ℝ) (I : Finset D') :
    mean W p (fun X => ∑ i ∈ I, f i X) = ∑ i ∈ I, mean W p (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem times (W : Finset V) (p : V → ℝ) (a : ℝ) (g : Finset V → ℝ) :
    mean W p (fun X => a * g X) = a * mean W p g := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem both (W : Finset V) (p : V → ℝ) (g h : Finset V → ℝ) :
    mean W p (fun X => g X + h X) = mean W p g + mean W p h := by
  simp only [mean,mul_add,sum_add_distrib]

theorem compare (hp : Valid p) (h₀ : ∀ X ∈ W.powerset, g X ≤ h X) :
    mean W p g ≤ mean W p h :=
  sum_le_sum fun _ h' => mul_le_mul_of_nonneg_left (h₀ _ h') (nonneg hp ..)

end
end Flagship.Containers.Routing.Rounding
