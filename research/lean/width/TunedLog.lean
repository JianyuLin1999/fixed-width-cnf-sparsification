import TunedInitial

/-!
# Logarithmic scale after rounding the number of labels
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {ε C D : ℝ}


def logarithm (ε : ℝ) := Real.log (2/ε)
def scale (k : ℕ) (ε : ℝ) := logarithm ε * min (k:ℝ) (logarithm ε) / (k*ε)
def coefficient := factor / (2:ℝ)^214

theorem coefficient_pos : 0 < coefficient :=
  div_pos factor_pos (by positivity)

theorem log_pos (he : 0 < ε) (he' : ε ≤ 1) : 0 < logarithm ε :=
  Real.log_pos ((lt_div_iff₀ he).mpr (by linarith))

theorem scale_nn (he : 0 < ε) (he' : ε ≤ 1) (k : ℕ) : 0 ≤ scale k ε := by
  have := log_pos he he'
  unfold scale
  positivity

theorem log_cost (a : Valid k d) (he : 0 < ε) (hr : rate k d < 32*ε) :
    logarithm ε ≤ 7*d := by
  have hh := height_pos a.positive d
  have h₁ := (div_lt_iff₀ (by positivity)).mp ((floor_rate a).trans_lt hr)
  have h₂ : 2/ε ≤ (2:ℝ)^(26+6*d) := by
    rw [div_le_iff₀ he]
    have hk : (k:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast a.fit
    rw [height,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₁
    have h₃ := mul_le_mul_of_nonneg_right hk
      (show (0:ℝ) ≤ ε*2^(5*d) by positivity)
    rw [show 26+6*d=26+(d+5*d) by omega,pow_add,pow_add (2:ℝ) d]
    linarith only [h₁,h₃]
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow]
  push_cast
  have hd : (2000:ℝ) ≤ d := by exact_mod_cast a.hd
  nlinarith only [hd,Real.log_two_lt_d9]

theorem log_min (a : Valid k d) (he : 0 < ε) (hr : rate k d < 32*ε) :
    min (k:ℝ) (logarithm ε) ≤ 7*(min k d:ℕ) := by
  rcases le_total k d with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (log_cost a he hr)

theorem scale_bound (a : Valid k d) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : rate k d < 32*ε) :
    coefficient * scale k ε ≤ ((2:ℝ)^202)⁻¹ * 2^(5*d) := by
  have hk := a.positive
  have h₀ := log_pos he he'
  have h₁ : logarithm ε * min (k:ℝ) (logarithm ε) ≤ 49 * capacity k d := by
    refine (mul_le_mul (log_cost a he hr) (log_min a he hr) (by positivity)
      (by positivity)).trans_eq ?_
    unfold capacity
    ring
  have h₂ := mul_le_mul_of_nonneg_left h₁ factor_pos.le
  have h₃ := height_pos hk d
  rw [rate,epsilon,div_lt_iff₀ (by positivity),height,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat] at hr
  unfold coefficient scale
  field_simp
  linarith only [h₂,hr,mul_pos (show 0 < (k:ℝ)*ε by positivity)
    (pow_pos (by norm_num : (0:ℝ)<2) (5*d))]

end
end Flagship.Tuned
