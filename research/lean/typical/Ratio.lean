import VolumesFit

/-!
# Convexity pays for exceptional children, including all future steps
-/
namespace Typical.Extensions
open Finset Induced
noncomputable section
variable {k n i j p t Q : ℕ}

theorem increasing_increment (k p : ℕ) (h : i ≤ j) :
    (i+p).choose k + j.choose k ≤ (j+p).choose k + i.choose k := by
  by_cases hk : k = 0
  · simp [hk]
  induction p with
  | zero => simp [Nat.add_comm]
  | succ p ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc j p,Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero hk),
      Nat.choose_succ_left (j+p) _ (Nat.pos_of_ne_zero hk)]
    have := Nat.choose_le_choose (k-1) (Nat.add_le_add_right h p)
    omega

theorem ratio_anti (hn : 0 < n) (k p : ℕ) (h : i ≤ j) :
    ratio n k j p ≤ ratio n k i p := by
  rw [ratio,ratio,div_le_div_iff₀ (loss_pos hn _ _) (loss_pos hn _ _),
    loss,loss,loss,loss,div_mul_div_comm,div_mul_div_comm,← pow_add,← pow_add]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (increasing_increment (k-1) p h))

theorem reserve_ratio (hn : 0 < n) (k i p t : ℕ) :
    loss n k (i+p*t) ≤ loss n k i * ratio n k i p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,← mul_assoc]
    have he : loss n k (i+p*t+p) = loss n k (i+p*t) * ratio n k (i+p*t) p :=
      by rw [ratio,mul_div_cancel₀ _ (loss_pos hn _ _).ne']
    rw [he]
    exact mul_le_mul ih (ratio_anti hn k p (Nat.le_add_right _ _))
      (ratio_pos hn _ _ _).le (mul_nonneg (loss_pos hn _ _).le (pow_nonneg (ratio_pos hn _ _ _).le _))

theorem exceptional_cost {a σ c : ℝ} (hn : 0 < n) (ha : 0 < a) (hs : 0 ≤ σ)
    (hq : i+p*(t+1) ≤ Q) (hr : 8 ≤ σ*a^2*loss n k Q)
    (hc : a^2*(c * ratio n k i p) ≤ 8) :
    c / (ratio n k i p)^t ≤ σ*loss n k i := by
  have hp := ratio_pos hn k i p
  have hh := (loss_anti n k hq).trans (reserve_ratio hn k i p (t+1))
  have hh' := hc.trans (hr.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
  rw [pow_succ _ t] at hh'
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < a^2 * ratio n k i p by positivity)
  linarith

end
end Typical.Extensions
