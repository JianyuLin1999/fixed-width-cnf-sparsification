import Rows

/-!
# The cost of one extension below the critical size

For any fixed subcritical cutoff the ideal number of next vertices
dominates every fixed power of the scale. Explicit polynomial margins
will suffice both for the union bound and for exceptional vertices.
-/
namespace Typical.Extensions
open Finset Induced Filter Signal
open scoped Classical Topology
noncomputable section
variable {k n i j Q : ℕ} {β γ c : ℝ}

theorem log_lower (hk : 2 ≤ k) (hn : 0 < n) (hs : 1 ≤ scale k n) :
    scale k n / logCoeff k ≤ Real.log n := by
  rw [div_le_iff₀ (logCoeff_pos _),mul_comm (Real.log _),← scale_power hk hn]
  exact le_self_pow₀ hs (by omega)

theorem margin (hk : 2 ≤ k) (hc : 0 < c) (B : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, B * scale k n^d ≤ Real.exp (c * scale k n) := by
  have ht := (Real.tendsto_exp_div_pow_atTop d).comp ((scale_top hk).const_mul_atTop hc)
  filter_upwards [ht.eventually_ge_atTop (B / c^d),(scale_top hk).eventually_gt_atTop 0]
    with n hn hs
  have hl : B / c^d ≤ Real.exp (c * scale k n) / (c * scale k n)^d := hn
  rwa [le_div_iff₀ (by positivity),mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hl

theorem log_margin (hk : 2 ≤ k) (hc : 0 < c) (B : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, B * scale k n^d ≤ Real.exp (c * Real.log n) := by
  filter_upwards [margin hk (div_pos hc (logCoeff_pos k)) B d,
    (scale_top hk).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with n h hs hn
  apply h.trans
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_lower hk hn hs) hc.le)

theorem poly_small (hk : 2 ≤ k) (B : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, B * scale k n^d ≤ (n:ℝ) := by
  filter_upwards [log_margin hk (show (0:ℝ)<1 by norm_num) B d,
    eventually_gt_atTop (0:ℕ)] with n h hn
  rwa [one_mul,Real.exp_log (by positivity)] at h

theorem log_cost (hk : 2 ≤ k) (hn : 0 < n) (hs : 0 ≤ scale k n)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hi : (i:ℝ) ≤ γ*scale k n) :
    (i.choose (k-1):ℝ) * Real.log 2 ≤ γ * Real.log n := by
  let p := k-1
  have hp : 0 < p := by unfold p; omega
  have hc : (p.factorial:ℝ) * i.choose p ≤ γ * scale k n ^ p := by
    calc
      _ ≤ (i:ℝ)^p := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose i p).symm.le.trans
          (Nat.descFactorial_le_pow i p)
      _ ≤ (γ * scale k n)^p := pow_le_pow_left₀ (by positivity) hi _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hg hg' hp.ne') (by positivity)
  have hf : (0:ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos _
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : scale k n ^ p = (p.factorial:ℝ)/Real.log 2 * Real.log n := scale_power hk hn
  rw [he] at hc
  change (i.choose p:ℝ)*_ ≤ _
  field_simp at hc
  linarith

theorem loss_large (hk : 2 ≤ k) (hn : 0 < n) (hs : 0 ≤ scale k n)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hi : (i:ℝ) ≤ γ*scale k n) :
    Real.exp ((1-γ)*Real.log n) ≤ loss n k i := by
  have hh := log_cost hk hn hs hg hg' hi
  rw [loss,le_div_iff₀ (by positivity),← Real.exp_log (by norm_num : (0:ℝ)<2),
    ← Real.exp_nat_mul,← Real.exp_add]
  apply le_trans _ (Real.exp_log (by positivity : (0:ℝ)<n)).le
  exact Real.exp_le_exp.mpr (by linarith)

theorem loss_anti (n k : ℕ) (h : i ≤ j) : loss n k j ≤ loss n k i := by
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.choose_le_choose _ h))

theorem loss_le (n k i : ℕ) : loss n k i ≤ (n:ℝ) := by
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

theorem loss_pos (hn : 0 < n) (k i : ℕ) : 0 < loss n k i := by
  unfold loss
  positivity

theorem cutoff_add (hk : 2 ≤ k) (hb : 0 < β) (hg : β < γ) (u : ℕ) :
    ∀ᶠ n in atTop, ((cutoff k β n + u:ℕ):ℝ) ≤ γ * scale k n := by
  filter_upwards [((scale_top hk).const_mul_atTop (sub_pos.mpr hg)).eventually_ge_atTop (u:ℝ),
    (scale_top hk).eventually_gt_atTop 0] with n h hs
  have hh : (cutoff k β n:ℝ) ≤ β * scale k n := Nat.floor_le (by positivity)
  change (u:ℝ) ≤ (γ-β)*scale k n at h
  rw [Nat.cast_add]
  linarith

theorem cutoff_loss (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1) (u : ℕ)
    (B : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, B * scale k n^d ≤ loss n k (cutoff k β n+u) := by
  obtain ⟨γ,hg,hg'⟩ := exists_between hb'
  filter_upwards [cutoff_add hk hb hg u,log_margin hk (sub_pos.mpr hg') B d,
    (scale_top hk).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hi hm hs hn
  exact hm.trans (loss_large hk hn hs.le (hb.trans hg).le hg'.le hi)

end
end Typical.Extensions
