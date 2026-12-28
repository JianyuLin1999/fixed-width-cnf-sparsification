import SeventeenSevenLocal

/-!
# Seven small finite certificates for the three-coordinate system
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

def antipodes : Fin 7 → Finset (Fin 7) :=
  ![{1,6},{2,5},{1,6},{1,6},{1,6},{1,6},{2,5}]

def marks : Fin 7 → Fin 6 → Fin 7 :=
  ![![2,4,3,5,3,4],![4,4,0,3,2,6],![4,4,0,1,3,5],![0,4,0,5,2,4],
    ![2,0,2,1,3,5],![0,0,2,3,2,4],![0,0,1,1,3,4]]

def opposite : Fin 6 → Fin 6 := ![3,4,5,0,1,2]

def score (x : Fin 7) (D : Finset (Fin 7)) :=
  ((univ : Finset (Fin 6)).filter fun i =>
    D ⊆ side i ∧ marks x i ∈ D).card

theorem marks_mem : ∀ x i, marks x i ∈ side i := by decide
theorem opposite_side : ∀ i, side (opposite i) = univ \ side i := by decide
theorem antipode_pair : ∀ x, (antipodes x).card = 2 := by decide
theorem side_size : ∀ i, 3 ≤ (side i).card ∧ (side i).card ≤ 4 := by decide

set_option maxHeartbeats 2000000 in
theorem large_score : ∀ x i, score x (side i) ≤ (antipodes x \ side i).card := by decide

set_option maxHeartbeats 3500000 in
theorem small_score : ∀ x j l, score x {j,l} + (if x ∈ ({j,l} : Finset (Fin 7)) then 1 else 0)
    ≤ (antipodes x \ {j,l}).card := by decide

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
