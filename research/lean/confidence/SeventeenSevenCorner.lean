import SeventeenSevenSmall
import SeventeenCommon

/-!
# Finite incidence facts for the corners with three neighbors
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

namespace Seven

def centre : Finset (Fin 7) := {0,1,2,4}
def tip : Finset (Fin 7) := {3,5,6}
def nb : Fin 7 → Finset (Fin 7) :=
  ![{1,2,4},{0,3,5},{0,3,6},∅,{0,5,6},∅,∅]
def away : Fin 7 → Fin 7 := ![0,0,0,4,0,2,1]

theorem centres : ∀ p ∈ centre, (nb p).card = 3 ∧ p ∉ nb p := by decide
theorem tips : ∀ x ∈ tip, away x ∈ centre ∧ x ≠ away x ∧ x ∉ nb (away x) := by decide
theorem side_tip : ∀ i, ∃ x ∈ tip, x ∈ side i := by decide
theorem halves : ∀ i j : Fin 6, i ≠ j → side i ≠ side j := by decide
theorem neigh_meet : ∀ p ∈ centre, ∀ j ∈ nb p, ∀ l ∈ nb p, j ≠ l →
    ∀ i, j ∈ side i → l ∈ side i → p ∈ side i := by decide
theorem tip_meet : ∀ x ∈ tip, ∀ j ∈ nb (away x),
    ∃ t, t ≠ x ∧ t ≠ j ∧ ∀ i, t ∈ side i → x ∈ side i ∨ j ∈ side i := by decide
theorem two_sides : ∀ p ∈ centre, ∀ j ∈ insert p (nb p),
    ∃ i l, i ≠ l ∧ p ∈ side i ∧ j ∈ side i ∧ p ∈ side l ∧ j ∈ side l := by decide

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
