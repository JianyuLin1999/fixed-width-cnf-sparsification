import SplitFamily

/-!
# An exponential majorant for the asymmetric branching estimate
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def radix : ℝ := 179/100

theorem radix_one : 1 ≤ radix := by unfold radix; norm_num
theorem radix_pos : 0 < radix := one_pos.trans_le radix_one

theorem radix_log : 2909/5000 ≤ log radix := by
  have he := Real.log_le_log (show (0:ℝ) < 2/radix by unfold radix; norm_num)
    (show (2:ℝ)/radix ≤ (1+5567/800000)^16 by unfold radix; norm_num)
  rw [log_div (by norm_num) radix_pos.ne',log_pow] at he
  push_cast at he
  linarith [Real.log_two_gt_d9,log_le_sub_one_of_pos (show (0:ℝ) < 1+5567/800000 by norm_num)]

theorem anchor_log : log (12/5) ≤ 877/1000 := by
  have he := Real.log_le_log (show (0:ℝ) < 6/5 by norm_num)
    (show (6:ℝ)/5 ≤ (1+1147/100000)^16 by norm_num)
  rw [log_pow] at he
  push_cast at he
  rw [show (12:ℝ)/5=2*(6/5) by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9,log_le_sub_one_of_pos (show (0:ℝ) < 1+1147/100000 by norm_num)]

theorem radix_tangent (hx : 1 ≤ x) :
    12/5*(1+2909/5000*x-877/1000) ≤ radix^x := by
  have he := Real.add_one_le_exp (log radix * x - log (12/5))
  rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<12/5)] at he
  rw [Real.rpow_def_of_pos radix_pos]
  linarith [anchor_log,mul_le_mul_of_nonneg_right radix_log (by linarith : 0 ≤ x)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
