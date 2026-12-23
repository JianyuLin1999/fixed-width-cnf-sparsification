import DegreeFanExample

/-!
# At logarithmic time a fixed fraction of the probability still avoids the transversals
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {W T : Finset V}
variable {m k : ℕ} {z : Fin m} {p a : ℝ}

theorem succ_le_pow (hm : 2 ≤ m) : m+1 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

def fanTime (m : ℕ) := Real.log (m+1) / m

theorem fan_time (hm : 2 ≤ m) :
    0 < fanTime m ∧ fanTime m ≤ Real.log 2 ∧
    (1-(1-chance (fanTime m))^m)^(m+1) ≤ Real.exp (-1) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < fanTime m := div_pos (Real.log_pos (by linarith)) (by linarith)
  refine ⟨ht,?_,?_⟩
  · rw [fanTime,div_le_iff₀ (by linarith : (0:ℝ) < m),mul_comm (Real.log 2),
      ←Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast succ_le_pow hm)
  have he : (1-chance (fanTime m))^m = (m+1:ℝ)⁻¹ := by
    rw [chance,sub_sub_cancel,←Real.exp_nat_mul,mul_neg,fanTime,
      mul_div_cancel₀ _ (by linarith),Real.exp_neg,Real.exp_log (by linarith)]
  rw [he]
  have h₁ : 0 ≤ 1-(m+1:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have h₂ : 1-(m+1:ℝ)⁻¹ ≤ Real.exp (-(m+1:ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp (-(m+1:ℝ)⁻¹)]
  refine (pow_le_pow_left₀ h₁ h₂ (m+1)).trans_eq ?_
  rw [←Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,mul_neg,mul_inv_cancel₀ (by linarith)]

theorem fan_ratio (hm : 2 ≤ m) :
    Real.log (m+1)/(1+fanTime m) ≤ m * chance (fanTime m) ∧
    m * chance (fanTime m) ≤ Real.log (m+1) := by
  have ha := (fan_time hm).1
  have hc : (m:ℝ) * fanTime m = Real.log (m+1) := by
    rw [fanTime,mul_div_cancel₀ _ (by exact_mod_cast (show m ≠ 0 by omega))]
  rw [←hc,mul_div_assoc]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp (fanTime m))
    rw [one_div,one_div,←Real.exp_neg] at h
    rw [div_le_iff₀ (by positivity),chance]
    have hg := mul_le_mul_of_nonneg_left h (show 0 ≤ fanTime m + 1 by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at hg
    nlinarith
  exact mul_le_mul_of_nonneg_left
    (by rw [chance];linarith [Real.add_one_le_exp (-(fanTime m))]) (by positivity)

end
end Flagship.Containers.Routing.Degree
