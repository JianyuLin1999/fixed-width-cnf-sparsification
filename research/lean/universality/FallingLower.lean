import Mathlib

/-!
# Elementary uniform lower bound for a falling factorial
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

theorem compare_desc (h : k ≤ m) (i : ℕ) (hi : i ≤ k) :
    m^i * k.descFactorial i ≤ k^i * m.descFactorial i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ha : m * (k-i) ≤ k * (m-i) := by
      rw [Nat.mul_sub,Nat.mul_sub,k.mul_comm m]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i h) _
    rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
    calc
      _ = (m * (k-i)) * (m^i * k.descFactorial i) := by ring
      _ ≤ (k * (m-i)) * (k^i * m.descFactorial i) :=
        Nat.mul_le_mul ha (ih (by omega))
      _ = _ := by ring

theorem lower_desc (h : k ≤ m) :
    (m:ℝ)^k ≤ (3:ℝ)^k * m.descFactorial k := by
  have hc := compare_desc h k le_rfl
  rw [Nat.descFactorial_self] at hc
  have ha : (m:ℝ)^k * k.factorial ≤ (k:ℝ)^k * m.descFactorial k := by exact_mod_cast hc
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have he := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k)
  have h₁ : Real.exp k ≤ (3:ℝ)^k := by
    simpa using pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) k
  apply le_of_mul_le_mul_right _ hf
  exact ha.trans ((mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_right h₁ hf.le)) (Nat.cast_nonneg _)).trans_eq (by ring))

end
end Flagship.Containers.Routing.Universality.Pivot
