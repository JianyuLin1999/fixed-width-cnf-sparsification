import EdgeSlope

/-!
# A periodic penalty for prices between consecutive integers
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def gap (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem gap_nn (x : ℝ) : 0 ≤ gap x := abs_nonneg _

theorem gap_le (x : ℝ) (n : ℕ) : gap x ≤ |x - n| := by
  simpa only [gap,Int.cast_natCast] using round_le x n

theorem gap_zero (x : ℝ) : gap x = 0 ↔ ∃ n : ℤ, x = (n : ℝ) := by
  refine ⟨fun h => ⟨round x,sub_eq_zero.mp (abs_eq_zero.mp h)⟩,?_⟩
  rintro ⟨n,rfl⟩
  simp [gap]

theorem gap_pos (h : ¬ ∃ n : ℤ, x = (n : ℝ)) : 0 < gap x :=
  (gap_nn _).lt_of_ne (Ne.symm (mt (gap_zero x).mp h))

theorem gap_lip (x y : ℝ) : gap x ≤ gap y + |x-y| := by
  apply (round_le x (round y)).trans
  rw [add_comm]
  exact abs_sub_le x y _

theorem gap_shift (x : ℝ) : gap (x-1) = gap x := by
  rw [gap,gap,round_sub_one,Int.cast_sub,Int.cast_one]
  congr 1
  ring

def penalty (d : ℝ) := min d |1-d|

theorem gap_step (x : ℝ) (hd : 0 ≤ d) : gap x - gap (x-d) ≤ penalty d := by
  apply le_min
  · have h := gap_lip x (x-d)
    rw [sub_sub_cancel,abs_of_nonneg hd] at h
    linarith only [h]
  have h := gap_lip (x-1) (x-d)
  rw [gap_shift,show x-1-(x-d) = -(1-d) by ring,abs_neg] at h
  linarith only [h]

theorem penalty_nn (hd : 0 ≤ d) : 0 ≤ penalty d := le_min hd (abs_nonneg _)

theorem penalty_le (hd : 0 ≤ d) : penalty d ≤ 2*d*|1-d| := by
  rcases le_total d (1/2) with h|h
  · exact (min_le_left _ _).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left
        (show 1/2 ≤ |1-d| by linarith [le_abs_self (1-d)]) hd])
  exact (min_le_right _ _).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
