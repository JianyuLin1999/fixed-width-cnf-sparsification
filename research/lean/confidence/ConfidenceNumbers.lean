import ConfidenceSlope

/-!
# Numerical bounds for the retry argument
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

theorem exp_five : Real.exp (5/8) ≤ 15/8 := by
  rw [←pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show (8:ℕ) ≠ 0 by decide),
    ←Real.exp_nat_mul,show ((8:ℕ):ℝ)*(5/8) = ((5:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans ?_
  norm_num

theorem exp_fifteen : Real.exp (15/4) ≤ 44 := by
  rw [←pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show (4:ℕ) ≠ 0 by decide),
    ←Real.exp_nat_mul,show ((4:ℕ):ℝ)*(15/4) = ((15:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans ?_
  norm_num

theorem chord (hx : 0 ≤ x) (hu : x ≤ 5/8) : Real.exp x ≤ 1 + 3/2*x := by
  have hh := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (5/8:ℝ))
    (show 0 ≤ 1-x*8/5 by linarith) (show 0 ≤ x*8/5 by positivity) (by ring)
  simp only [smul_eq_mul, Real.exp_zero,mul_zero,zero_add,mul_one] at hh
  rw [show x*8/5*(5/8)=x by ring] at hh
  nlinarith [exp_five]

theorem radius (hh : 5 ≤ h) :
    (32:ℝ) ≤ 2^h ∧ 4*(h:ℝ)/2^h ≤ 5/8 := by
  refine ⟨by simpa only [show (2:ℝ)^5=32 by norm_num] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh,?_⟩
  rw [div_le_iff₀ (by positivity)]
  induction h,hh using Nat.le_induction with
  | base => norm_num
  | succ h hh hi =>
    rw [pow_succ,Nat.cast_succ]
    linarith [show (5:ℝ) ≤ h by exact_mod_cast hh]

theorem decay (hh : 5 ≤ h) :
    99*(2:ℝ)^h*Real.exp (-(2*h)) ≤ 6/2^h := by
  have h₂ : 36/5 ≤ Real.exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hh' := pow_le_pow_right₀ (show (1:ℝ) ≤ 9/5 by norm_num) hh
  have hi := mul_le_mul_of_nonneg_right (show (99:ℝ) ≤ 6*(9/5)^h by linarith)
    (show (0:ℝ) ≤ 4^h by positivity)
  rw [mul_assoc 6,←mul_pow,show (9:ℝ)/5*4 = 36/5 by norm_num,show (4:ℝ)=2*2 by norm_num,mul_pow] at hi
  rw [Real.exp_neg,mul_comm 2 (h:ℝ),Real.exp_nat_mul,←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_le_pow_left₀ (by norm_num) h₂ h]

end
end Flagship.Containers.Routing.Precision
