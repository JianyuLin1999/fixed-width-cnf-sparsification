import SlotBound

/-!
# A tunable field, independent of the number of roles
-/
namespace Flagship.Tuned
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Restore Challenge

structure Valid (k d : ℕ) : Prop where
  hk : 2 ≤ k
  hd : 2000 ≤ d
  room : k^4 ≤ 2^d

theorem Valid.fit (a : Valid k d) : k ≤ 2^d :=
  (Nat.le_self_pow (by decide : 4 ≠ 0) k).trans a.room

theorem fourth (hd : 2000 ≤ d) : d^4 ≤ 2^d := by
  have aux : 16 ≤ d := by omega
  clear hd
  induction d, aux using Nat.le_induction with
  | base => norm_num
  | succ d h ih =>
    have h₁ : 8*(d+1) ≤ 9*d := by omega
    have h₂ := Nat.pow_le_pow_left h₁ 4
    rw [mul_pow,mul_pow] at h₂
    rw [pow_succ 2 d]
    norm_num only [Nat.reducePow] at h₂
    omega

theorem diagonal (hk : 2 ≤ k) (hd : 2000 ≤ d) (h : k ≤ d) : Valid k d :=
  ⟨hk,hd,(Nat.pow_le_pow_left h _).trans (fourth hd)⟩

theorem reserve (a : Valid k d) :
    40 * (k:ℝ)^2 * factor d < (2:ℝ)^d := by
  have hh : (k:ℝ)^4 ≤ 2^d := by exact_mod_cast a.room
  have h₁ : (k:ℝ)^2 ≤ (2:ℝ)^((d:ℝ)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
    exact hh
  have hd' : (2000:ℝ) ≤ d := by exact_mod_cast a.hd
  have h₂ : 40 < (2:ℝ)^((d:ℝ)/4) := by
    refine lt_of_lt_of_le (by norm_num : (40:ℝ) < 2^6) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;linarith)
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right (mul_lt_mul h₂ h₁
    (by have : 0 < k := lt_of_lt_of_le (by decide) a.hk; positivity) (by positivity))
    (factor_pos d)) ?_
  unfold factor
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show (d:ℝ)/4 + (d:ℝ)/2 + (d:ℝ)/4 = d by ring, Real.rpow_natCast]


/-- The sum of the extraction and rescue errors is strictly below rho squared. -/
theorem local_gap {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hmin : 1 / (4 * (k : ℝ)) ≤ ρ) (a : Valid k d) :
    factor d * (2 * (k : ℝ) * ρ / (2 : ℝ)^d) +
      4 * ρ * factor d * (2 / (2 : ℝ)^(2*d)) * k < ρ^2 := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by have := a.hk;omega)
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hmin
  have hf := factor_pos d
  have hx : 10 * (k : ℝ) * factor d / (2 : ℝ)^d < 1 / (4 * k) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [reserve a]
  have hpow : (2 : ℝ)^d ≤ (2 : ℝ)^(2*d) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ factor d * (2 * (k : ℝ) * ρ / (2 : ℝ)^d) +
        4 * ρ * factor d * (2 / (2 : ℝ)^d) * k := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_right _ hkp.le
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hρ) hf.le)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    _ = ρ * (10 * (k : ℝ) * factor d / (2 : ℝ)^d) := by ring
    _ < ρ^2 := by rw [sq]; exact mul_lt_mul_of_pos_left (hx.trans_le hmin) hp


end
end Flagship.Tuned
