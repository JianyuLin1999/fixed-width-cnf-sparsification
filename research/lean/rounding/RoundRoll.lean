import RoundProductMean
import RoundProjection
import RoundTime

/-!
# Independent selection and the chance of missing every projected test
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def batch (A : Graph V) (X T : Finset V) :=
  A.filter fun S => (S \ X).Nonempty ∧ S \ X ⊆ T

def roll (b : Finset V → ℝ) (k : ℕ) (S : Finset V) :=
  1 - Real.exp (-(time k * b S))

omit [DecidableEq V] in
theorem roll_valid (hk : 0 < k) (hb : ∀ S, 0 ≤ b S) : Valid (roll b k) := by
  intro S
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (time_nn hk) (hb S)))),
    sub_le_self _ (Real.exp_pos _).le⟩

omit [DecidableEq V] in
theorem roll_le (b : Finset V → ℝ) (k : ℕ) (S : Finset V) :
    roll b k S ≤ time k * b S := by
  unfold roll
  linarith [Real.add_one_le_exp (-(time k * b S))]

theorem no_hit (A : Graph V) (b : Finset V → ℝ) (k : ℕ) (X T : Finset V) :
    mean A (roll b k) (fun G => if Disjoint G (batch A X T) then 1 else 0) =
    Real.exp (-(time k * projected A b X T)) := by
  rw [batch,absent (filter_subset _ A),projected,← sum_filter,
    mul_sum,←sum_neg_distrib,Real.exp_sum]
  exact prod_congr rfl fun S _ => by simp [roll]

theorem selected (p : Finset V → ℝ) (hs : S ∈ A) :
    mean A p (fun G => if S ∈ G then 1 else 0) = p S := by
  simpa [product] using present (singleton_subset_iff.mpr hs) p

end
end Flagship.Containers.Routing.Rounding
