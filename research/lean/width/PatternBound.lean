import CompileCNF
import CodingCost

/-!
# A common bound for the number of short subsets

The same tilt controls the dictionary for a lower bound and the
library of definitions in a constructive upper bound.
-/
namespace Flagship.Grouping
open Finset Projected
noncomputable section
variable {p u : ℕ} {v T γ : ℝ}

theorem truncate (u p : ℕ) : B u p = Typical.volume u (min p u) := by
  unfold B Typical.volume
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_left _ _)))
  intro i hi ht
  apply Nat.choose_eq_zero_of_lt
  simp only [mem_range] at hi ht
  omega

theorem tilted (hT : 1 ≤ T) (hu : (u:ℝ) ≤ v*T) (p : ℕ) :
    (B u p : ℝ) ≤ Real.exp (v + p * Real.log T) := by
  have htp : 0 < T := zero_lt_one.trans_le hT
  have ht := Real.log_nonneg hT
  have hw := Typical.volume_weighted (min_le_right p u) (inv_nonneg.mpr htp.le)
    (inv_le_one_of_one_le₀ hT)
  rw [inv_pow,← div_eq_mul_inv,← truncate] at hw
  apply le_trans (b:=Real.exp (v + (min p u:ℕ) * Real.log T))
  · rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log htp]
    apply (div_le_iff₀ (by positivity : 0 < T^(min p u))).mp
    refine hw.trans ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) u).trans ?_)
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← div_eq_mul_inv]
    exact (div_le_iff₀ htp).mpr hu
  rw [Real.exp_le_exp]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left p u) ht) _

theorem pattern_rate (hg : 1 ≤ γ) (hp : 0 < p) :
    (B ⌈γ*p⌉₊ p:ℝ) ≤ Real.exp ((2+Real.log γ)*p) := by
  have hg' : 0 < γ := zero_lt_one.trans_le hg
  have h : 1 ≤ γ*p := one_le_mul_of_one_le_of_one_le hg (by exact_mod_cast hp)
  have hu : (⌈γ*p⌉₊:ℝ) ≤ p*(2*γ) := by
    have ht := Nat.ceil_lt_add_one (zero_le_one.trans h)
    nlinarith only [ht,h]
  apply (tilted (by linarith : 1 ≤ 2*γ) hu p).trans
  rw [Real.exp_le_exp,Real.log_mul (by norm_num) hg'.ne']
  nlinarith only [mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by
    linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) p)]

theorem linear_le_rate (hg : 1 ≤ γ) (hp : 0 < p) :
    γ*p ≤ Real.exp ((2+Real.log γ)*p) := by
  have hg' : 0 < γ := zero_lt_one.trans_le hg
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hg'.ne' (by positivity)]
  nlinarith only [Real.log_nonneg hg,hp',Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<p)]

end
end Flagship.Grouping
