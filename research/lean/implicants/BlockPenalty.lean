import BlockSequence

/-!
# The price of an unbalanced choice in a row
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

def penalty (k : ℕ) := (1 - scalar (k-1)) / ((k:ℝ) * scalar k)

theorem full_step (hk : 0 < k) :
    ((k:ℝ)-1) * scalar (k-1) + 1 = 2 * (k:ℝ) * scalar k := by
  have h := step (k-1)
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one] at h
  linarith

theorem beta_pos (hk : 0 < k) : 0 < (k:ℝ)*scalar k :=
  mul_pos (by positivity) (pos hk)

theorem penalty_lb (hk : 0 < k) : 1/2 ≤ penalty k := by
  apply (le_div_iff₀ (beta_pos hk)).mpr
  linarith only [at_most_one k,half (k-1)]

theorem penalty_nn (hk : 0 < k) : 0 ≤ penalty k :=
  (by norm_num : (0:ℝ) ≤ 1/2).trans (penalty_lb hk)

theorem beta_half (hk : 0 < k) : 0 ≤ 2 * ((k:ℝ)*scalar k) - 1 := by
  have h := full_step hk
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [h,mul_nonneg (sub_nonneg.mpr hh) (nn (k-1))]

theorem five (hk : 0 < k) : 4 * ((k:ℝ)*scalar k) ≤ 5 * penalty k := by
  rcases le_or_gt k 5 with ht|ht
  · interval_cases k <;> norm_num [penalty,scalar,activity]
  rw [penalty,←mul_div_assoc]
  apply (le_div_iff₀ (beta_pos hk)).mpr
  have hx := smaller (by decide : 0 < 5) (show 5 ≤ k-1 by omega)
  have hl : scalar 5 ≤ 1/5 := by norm_num [scalar,activity]
  have hh := at_most_one k
  linarith only [hx,hl,hh,mul_le_mul_of_nonneg_right hh (beta_pos hk).le]

theorem lift_step (hk : 0 < k) {m v t g : ℝ}
    (h : scalar (k-1) * (m-t) + t + scalar k * g ≤ 2 * scalar k * v) :
    g + penalty k * ((k:ℝ) * t - m) ≤ 2 * (v-m) := by
  apply le_of_mul_le_mul_left _ (beta_pos hk)
  rw [mul_add,←mul_assoc _ (penalty k),penalty,mul_div_cancel₀ _ (beta_pos hk).ne']
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k),
    congrArg (· * m) (full_step hk)]

end Stability

end
end Flagship.Containers.Routing.Transversal
