import RoundMerger

/-!
# The sum of all changes at a maximizing coloring
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

variable [Fintype V]

theorem best (C : Graph V) (k n : ℕ) :
    ∃ f : V → V, ∀ g : V → V,
      ∑ T ∈ C, score k n T g ≤ ∑ T ∈ C, score k n T f := by
  obtain ⟨f,_,hm⟩ := exists_max_image univ
    (fun f : V → V => ∑ T ∈ C, score k n T f) ⟨id,mem_univ _⟩
  exact ⟨f,fun g => hm g (mem_univ _)⟩

omit [Fintype V] in
theorem maximal_moves (hm : ∀ g : V → V,
    ∑ T ∈ C, score k n T g ≤ ∑ T ∈ C, score k n T f) (S : Finset V) :
    ∑ T ∈ C, change k n T f S ≤ 0 := by
  unfold change
  rw [sum_comm]
  apply sum_nonpos
  intro u _
  rw [sum_comm]
  exact sum_nonpos fun v _ => by rw [sum_sub_distrib]; exact sub_nonpos.mpr (hm _)

end
end Flagship.Containers.Routing.Rounding
