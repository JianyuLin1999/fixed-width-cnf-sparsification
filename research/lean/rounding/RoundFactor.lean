import RoundTrace

/-!
# The potential for a given number of colors
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

/-- Potential of a pure n-set supported on l colors, with tests of size at most k. -/
def level (k n l : ℕ) : ℝ :=
  (l-1).factorial / (16*(n:ℝ)*k^2)^(l-1)

theorem level_one (k n : ℕ) : level k n 1 = 1 := by simp [level]

theorem level_nn (k n l : ℕ) : 0 ≤ level k n l := by
  unfold level
  positivity

theorem level_drop (hk : 0 < k) (hn : 0 < n) (hl : 2 ≤ l) :
    ((l:ℝ)-1) * level k n (l-1) = 16*n*k^2 * level k n l := by
  have hx : 0 < (16:ℝ)*n*k^2 := by positivity
  unfold level
  rw [show l - 1 = l-1-1+1 by omega]
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hl' : ((l-1-1+1:ℕ):ℝ) = l-1 := by rw [show l-1-1+1 = l-1 by omega,Nat.cast_sub (by omega)];norm_num
  rw [hl',Nat.add_sub_cancel]
  field_simp
  rw [pow_succ]
  ring

theorem level_floor (hk : 0 < k) (hn : 0 < n) :
    1 ≤ (48*(k:ℝ)^2)^n * level k n n := by
  have he := Real.pow_div_factorial_le_exp n (by positivity) (n-1)
  have hx : Real.exp n ≤ (3:ℝ)^n := by
    rw [←mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hm := (div_le_iff₀ (by positivity : (0:ℝ) < (n-1).factorial)).mp (he.trans hx)
  have hb : 1 ≤ 16*(k:ℝ)^2 := by
    have hl : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  unfold level
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul,
    show (16:ℝ)*n*k^2 = 16*k^2*n by ring,
    show (48:ℝ)*k^2 = 16*k^2*3 by ring,mul_pow (16*(k:ℝ)^2) (n:ℝ),
    mul_pow (16*(k:ℝ)^2) 3,mul_assoc ((16*(k:ℝ)^2)^n)]
  exact mul_le_mul (pow_le_pow_right₀ hb (Nat.sub_le _ _)) hm (by positivity) (by positivity)

end
end Flagship.Containers.Routing.Rounding
