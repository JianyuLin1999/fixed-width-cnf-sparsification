import RoundFactor

/-!
# An exponential bound uniform in the ambient size
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def scale (k : ℕ) : ℝ := 144 * k^5

theorem scaled (hk : 0 < k) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : n*(x * level k n n) ≤ (k^2+2)*((k:ℝ)*y)) :
    x ≤ scale k ^ n * y := by
  have hl := level_nn k n n
  have h₀ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : (k:ℝ)^2 + 2 ≤ 3 * k^2 := by nlinarith
  have h₃ : 1 ≤ 3*(k:ℝ)^3 := by
    have : 1 ≤ (k:ℝ)^3 := one_le_pow₀ h₀
    linarith
  have h₄ : x * level k n n ≤ (3*(k:ℝ)^3)^n*y := by
    calc
      _ ≤ n * (x * level k n n) := le_mul_of_one_le_left (by positivity) h₁
      _ ≤ ((k:ℝ)^2+2)*(k*y) := hh
      _ ≤ 3*(k:ℝ)^2*(k*y) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = 3*(k:ℝ)^3*y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ h₃ hn.ne') hy
  calc
    _ ≤ x * ((48*(k:ℝ)^2)^n * level k n n) := le_mul_of_one_le_right hx (level_floor hk hn)
    _ = (48*(k:ℝ)^2)^n * (x * level k n n) := by ring
    _ ≤ (48*(k:ℝ)^2)^n * ((3*(k:ℝ)^3)^n * y) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by rw [←mul_assoc,←mul_pow,scale]; ring

end
end Flagship.Containers.Routing.Rounding
