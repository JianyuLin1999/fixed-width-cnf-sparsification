import SoftTouching

/-!
# A summable error for the numbered classes
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

def den (j : ℕ) := (j+1)*(j+2)

def overhead (j : ℕ) : ℝ := 32 / den j

theorem den_pos (j : ℕ) : 0 < den j := by unfold den;positivity

theorem positive_error (j : ℕ) : 0 < overhead j := by
  have := den_pos j
  unfold overhead
  positivity

theorem root_cap (e : ℕ) : e ≤ 2^(e-1) := by
  have := Nat.lt_two_pow_self (n:=e-1)
  omega

theorem integer_factor (hm : m ≤ 2^(k-1)) (hk : 1 ≤ k) (hj : j ≤ 2*k^2) :
    m*den j ≤ 16 * 32^(k-1) := by
  have h₁ : j+2 ≤ 4*k^2 := by nlinarith
  have h₂ := h₁.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (root_cap k) 2))
  refine (Nat.mul_le_mul hm (Nat.mul_le_mul ((Nat.le_succ _).trans h₂) h₂)).trans_eq ?_
  rw [show (32:ℕ) = 2^5 by decide,←pow_mul (2:ℕ) 5,mul_comm 5, pow_mul]
  ring

theorem fraction_factor (hm : m ≤ 2^(k-1)) (hk : 1 ≤ k) (hj : j ≤ 2*k^2)
    (hq : 0 < q) (ha : 96*q ≤ a) :
    (m:ℝ)*(q*(3*q/a)^(k-1)) ≤ q*(overhead j/2) := by
  have hp : 0 < a := by linarith
  have h : 3*q/a ≤ 1/32 := by rw [div_le_div_iff₀ hp (by norm_num)];linarith
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h (k-1)) hq.le)
      (Nat.cast_nonneg _)).trans ?_
  have hu : (m:ℝ)*den j ≤ 16 * (32:ℝ)^(k-1) := by exact_mod_cast integer_factor hm hk hj
  have hd := den_pos j
  unfold overhead
  rw [div_pow, one_pow]
  field_simp
  linarith

end
end Flagship.Containers.Routing.Soft.Families
