import TunedSteps

/-!
# An explicit polynomial rate range for the continuous lower bound
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {ε C D : ℝ}


def first (k : ℕ) := max 2000 (Nat.clog 2 (k^4))
def limit (k : ℕ) : ℝ := 1/((2:ℝ)^10020 * (k:ℝ)^21)

theorem ready (hk : 2 ≤ k) : Valid k (first k) := by
  refine ⟨hk,le_max_left _ _,(Nat.le_pow_clog (by decide : 1 < 2) (k^4)).trans ?_⟩
  exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)

set_option exponentiation.threshold 2001 in
theorem first_size (hk : 2 ≤ k) : 2^first k ≤ 2^2000*k^4 := by
  have hk' : 1 < k^4 := one_lt_pow₀ (by omega) (by norm_num)
  have hc : 0 < Nat.clog 2 (k^4) := by
    by_contra! he
    have h := Nat.le_pow_clog (by decide : 1 < 2) (k^4)
    rw [show Nat.clog 2 (k^4) = 0 by omega,pow_zero] at h
    omega
  have hh : 2^Nat.clog 2 (k^4) ≤ 2*k^4 := by
    have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hk'
    exact le_trans (by rw [← pow_succ', Nat.pred_eq_sub_one,Nat.sub_add_cancel hc])
      (Nat.mul_le_mul_left 2 ht.le)
  unfold first
  rcases le_total 2000 (Nat.clog 2 (k^4)) with h|h
  · rw [max_eq_right h]
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2000 ≠ 0) 2))
  rw [max_eq_left h]
  exact Nat.le_mul_of_pos_right _ (lt_trans zero_lt_one hk')

theorem first_height (hk : 2 ≤ k) : height k (first k) ≤ 2^10000*k^21 := by
  rw [height,Nat.mul_comm 5,pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (first_size hk) 5)).trans_eq ?_
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_left_comm k,← pow_succ']

theorem limit_pos (hk : 0 < k) : 0 < limit k := by unfold limit;positivity

theorem limit_le (hk : 0 < k) : limit k ≤ 1 := by
  unfold limit
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by exact_mod_cast hk))) |>.trans_eq (one_div_one)

theorem floor_rate (h : Valid k d) :
    1/((2:ℝ)^20*height k d) ≤ rate k d := by
  have hp := height_pos h.positive d
  rw [rate,epsilon,factor]
  field_simp
  linarith only [cap_one h]

theorem start_rate (hk : 2 ≤ k) : limit k ≤ rate k (first k) := by
  refine le_trans ?_ (floor_rate (ready hk))
  unfold limit
  have hp := height_pos (ready hk).positive (first k)
  apply one_div_le_one_div_of_le (by positivity)
  have h' : (height k (first k):ℝ) ≤ 2^10000*(k:ℝ)^21 := by exact_mod_cast first_height hk
  exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq
    (by rw [← mul_assoc,← pow_add])

end
end Flagship.Tuned
