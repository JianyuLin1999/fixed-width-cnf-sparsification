import RoundCount

/-!
# A logarithmic parameter for independent selection
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def time (k : ℕ) := 2 * Real.log (2*(k:ℝ)*scale k)

def factor (k : ℕ) := 5 + 3 * time k

theorem scale_one (hk : 0 < k) : (1:ℝ) ≤ scale k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold scale
  linarith [show 1 ≤ (k:ℝ)^5 from one_le_pow₀ h]

theorem time_nn (hk : 0 < k) : 0 ≤ time k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact mul_nonneg (by norm_num) (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (by linarith : (1:ℝ) ≤ 2*k) (scale_one hk)))

theorem saved (hk : 0 < k) (hn : 0 < n) (hh : n - 1/2 ≤ x) :
    scale k ^ n * ((k:ℝ)^n * Real.exp (-(time k * x))) ≤ (1/2:ℝ)^n := by
  have hp := time_nn hk
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := scale_one hk
  have hx : Real.exp (-(time k * x)) ≤ (1/(2*k*scale k))^n := by
    rw [one_div,inv_pow,←Real.exp_log (show 0 < 2*(k:ℝ)*scale k by positivity),
      ←Real.exp_nat_mul,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    unfold time at hp ⊢
    nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)) ?_
  rw [←mul_pow,←mul_pow]
  have he : scale k * ((k:ℝ) * (1/(2*k*scale k))) = (1:ℝ)/2 := by field_simp
  rw [he]

end
end Flagship.Containers.Routing.Rounding
