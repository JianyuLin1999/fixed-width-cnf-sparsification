import BlockFactor

/-!
# The finite geometric mean for a fair sample
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

theorem pos (hk : 0 < k) : 0 < scalar k := positive (by norm_num) (by norm_num) hk

theorem nn (k : ℕ) : 0 ≤ scalar k := activity_nn (by norm_num) (by norm_num) _

theorem half (k : ℕ) : scalar k ≤ 1/2 := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · norm_num [scalar,activity]
  exact (rate_mono (by norm_num : (1/2:ℝ) ≤ 1) (by decide : 0 < 1) hk).trans_eq
    (by norm_num [activity])

theorem smaller (hn : 0 < n) (hk : n ≤ k) : scalar k ≤ scalar n :=
  rate_mono (by norm_num) hn hk

theorem by_size (k : ℕ) : (k:ℝ) * scalar k = 1 - (1/2:ℝ)^k := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp
  rw [scalar,activity,mul_div_cancel₀ _ (by positivity)]
  norm_num

theorem at_most_one (k : ℕ) : (k:ℝ) * scalar k ≤ 1 := by
  rw [by_size]
  exact sub_le_self _ (by positivity)

theorem step (k : ℕ) :
    (k:ℝ) * scalar k + 1 = 2 * (k+1:ℝ) * scalar (k+1) := by
  have h := by_size (k+1)
  rw [Nat.cast_succ,pow_succ] at h
  rw [by_size]
  linarith only [h]

theorem compare_step (k : ℕ) {m t : ℝ} (hu : m ≤ (k+1:ℝ) * t) :
    2 * scalar (k+1) * m ≤ scalar k * (m-t) + t := by
  have hp := mul_nonneg (sub_nonneg.mpr ((half k).trans (by norm_num : (1/2:ℝ) ≤ 1)))
    (sub_nonneg.mpr hu)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k:ℝ)+1 by positivity)
  linarith only [hp,congrArg (· * m) (step k)]

end Stability

end
end Flagship.Containers.Routing.Transversal
