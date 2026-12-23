import KeepFaces

/-!
# Uniform full layers attain the weighted recurrence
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

def model (n : ℕ) (b : ℝ) (j : ℕ) := (n.choose j:ℝ) * b^j

theorem model_step (hj : j ≤ n) (t : ℝ) (hn : 0 < n) :
    n * ((j:ℝ)+1) * model n (t/n) (j+1) = ((n:ℝ)-j) * t * model n (t/n) j := by
  have h : (n.choose (j+1):ℝ) * ((j:ℝ)+1) = (n.choose j:ℝ) * ((n:ℝ)-j) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj] using
      congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n j)
  unfold model
  rw [pow_succ]
  calc
    _ = (n.choose (j+1):ℝ) * ((j:ℝ)+1) * t * (t/n)^j := by field_simp
    _ = _ := by rw [h]; ring

variable {L : Finset V → Prop}

theorem ratio_step (hl : closedUnder L) (hq : ∀ v, 0 ≤ q v)
    (hw : W.card ≤ n) (ht : charge q W ≤ t) (ht₀ : 0 ≤ t) (hn : 0 < n)
    (h₀ : m ≤ j) (hj : j ≤ n) :
    faceMass L q W j * model n (t/n) m ≤ model n (t/n) j * faceMass L q W m := by
  induction j, h₀ using Nat.le_induction with
  | base => exact le_of_eq (mul_comm ..)
  | succ j _ ih =>
    have h : j ≤ n := by omega
    apply le_of_mul_le_mul_left _ (show 0 < n * ((j:ℝ)+1) by positivity)
    have hu : 0 ≤ model n (t/n) m := by unfold model; positivity
    rw [←mul_assoc,←mul_assoc _ _ (faceMass ..),model_step h t hn]
    refine le_trans (mul_le_mul_of_nonneg_right (adjacent_layers hl hq hw ht h) hu) ?_
    rw [mul_assoc (((n:ℝ)-j)*t),mul_assoc (((n:ℝ)-j)*t)]
    exact mul_le_mul_of_nonneg_left (ih h) (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) ht₀)

end
end Flagship.Containers.Routing.Persistence
