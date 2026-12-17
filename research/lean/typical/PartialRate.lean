import PartialDesign

/-!
# Effective rate at small net recall
-/
namespace Typical.Partial
open Finset Filter Induced Signal
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {M : ℕ → ℕ} {d : ℕ → ℝ} {α A : ℝ}

def Effective (k : ℕ) (M : ℕ → ℕ) (d : ℕ → ℝ) (α : ℝ) :=
  Tendsto (fun n => Real.log ((M n:ℝ)/(1-d n)) / scale k n) atTop (𝓝 α)

def Slow (k : ℕ) (d : ℕ → ℝ) :=
  Tendsto (fun n => -Real.log (d n) / (scale k n*Real.log n)) atTop (𝓝 0)

def boosted (M : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) := M n*groups (d n)

theorem boosted_pos (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n < 1) :
    ∀ᶠ n in atTop, 0 < boosted M d n := by
  filter_upwards [hM,hd] with n hm h
  exact Nat.mul_pos hm (groups_pos h.1 h.2)

theorem factor (M : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) :
    (M*groups δ:ℝ) ≤ M/(1-δ) ∧ (M:ℝ)/(1-δ) ≤ 4*(M*groups δ:ℝ) := by
  have hp : 0 < 1-δ := by linarith
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  have hm : 0 ≤ (M:ℝ) := by positivity
  constructor
  · rw [mul_assoc]
    exact mul_le_of_le_one_right hm ((groups_cost hd').trans (by linarith))
  · linarith [mul_le_mul_of_nonneg_left (groups_gain hd hd') hm]

theorem boosted_rate (hk : 2 ≤ k) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n < 1) (hr : Effective k M d α) :
    Tendsto (fun n => Real.log (boosted M d n) / scale k n) atTop (𝓝 α) := by
  unfold Effective at hr
  have hl := hr.sub ((scale_top hk).inv_tendsto_atTop.const_mul (Real.log 4))
  rw [mul_zero,sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
  · filter_upwards [hd,hM,boosted_pos hM hd,(scale_top hk).eventually_gt_atTop 0]
      with n hn hm hb hs
    have hp : (0:ℝ) < 1-d n := by linarith [hn.2]
    have hx : (M n:ℝ)/(1-d n) ≤ 4*(boosted M d n:ℝ) := by
      rw [boosted,Nat.cast_mul]
      exact (factor _ hn.1 hn.2).2
    have hh := Real.log_le_log (by positivity) hx
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    rw [Pi.inv_apply,← div_eq_mul_inv,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  · filter_upwards [hd,boosted_pos hM hd,(scale_top hk).eventually_gt_atTop 0]
      with n hn hb hs
    apply div_le_div_of_nonneg_right _ hs.le
    apply Real.log_le_log (by positivity)
    rw [boosted,Nat.cast_mul]
    exact (factor _ hn.1 hn.2).1

theorem pay_probes (hk : 2 ≤ k) (ha : α < A) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n < 1) (hr : Effective k M d α) :
    ∀ᶠ n in atTop, (M n:ℝ)*(price A (scale k n)+price A (scale k n)*(1+d n)) < 1-d n := by
  have hv := fee_vanish hk ha (boosted_rate hk hM hd hr)
  filter_upwards [hd,hv.eventually_lt_const (by norm_num : (0:ℝ) < 1/12)] with n hn h
  let z := price A (scale k n)
  have hz : 0 < z := Real.exp_pos _
  have hp : 0 < 1-d n := by linarith [hn.2]
  have he : (M n:ℝ) ≤ 4*(boosted M d n:ℝ)*(1-d n) := by
    rw [boosted,Nat.cast_mul]
    exact (div_le_iff₀ hp).mp (factor _ hn.1 hn.2).2
  change (M n:ℝ)*(z+z*(1+d n)) < _
  change (boosted M d n:ℝ)*z < 1/12 at h
  have h₀ : z+z*(1+d n) ≤ 3*z := by nlinarith [hn.2]
  apply (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)).trans_lt
  linarith [mul_le_mul_of_nonneg_right he hz.le,mul_lt_mul_of_pos_right h hp]

end
end Typical.Partial
