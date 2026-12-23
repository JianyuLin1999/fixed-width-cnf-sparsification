import RoundFactor

/-!
# Summing the gain on a partition with at least two parts
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem improvement (hk : 0 < k) (hn : 0 < n) (hl : 2 ≤ l) (hm : l ≤ n)
    (hc : ((l:ℝ)-1)/2 ≤ c) (hx : x ≤ c + n) :
    n * level k n l ≤ c * level k n (l-1) - x * (k^2 * level k n l) := by
  have h₀ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 2 ≤ (l:ℝ) := by exact_mod_cast hl
  have h₂ : (l:ℝ) ≤ n := by exact_mod_cast hm
  have h₃ := level_nn k n (l-1)
  have h₄ := level_nn k n l
  have he := level_drop hk hn hl
  have hp : 2*(k:ℝ)^2 * level k n l ≤ level k n (l-1) := by
    have hv := mul_le_mul_of_nonneg_right (by linarith : (l:ℝ)-1 ≤ n) h₃
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    linarith [mul_nonneg (show 0 ≤ (n:ℝ)*k^2 by positivity) h₄]
  have hg := mul_le_mul_of_nonneg_right hc h₃
  have hg' := mul_le_mul_of_nonneg_right hx (show 0 ≤ (k:ℝ)^2 * level k n l by positivity)
  have hc' := mul_le_mul_of_nonneg_left hp (show 0 ≤ c by linarith)
  have hv := mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ (k:ℝ)^2)
    (show 0 ≤ n * level k n l by positivity)
  linarith [show 0 ≤ (n:ℝ) * k^2 * level k n l by positivity]

end
end Flagship.Containers.Routing.Rounding
