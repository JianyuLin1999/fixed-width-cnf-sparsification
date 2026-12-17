import LowerScale

/-!
# High-probability local extension counts
-/
namespace Typical.Extensions
open Finset Induced Filter Signal
open scoped Classical Topology
noncomputable section
variable {k n Q : ℕ} {β r : ℝ}

def tol (r : ℝ) := (r^8)⁻¹

theorem tol_pos (hr : 0 < r) : 0 < tol r := by unfold tol; positivity
theorem tol_le (hr : 1 ≤ r) : tol r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr)

theorem rows_good (hk : 2 ≤ k) (hn : 0 < n) (hr : 1 ≤ r) (hq : (Q:ℝ) ≤ r)
    (hl : Real.log n ≤ r^k)
    (hm : 128*r^(k+1+16) ≤ loss n k (Q+1)) :
    prob (fails (fun H : Graph n k => Rows H Q (tol r))) ≤ Real.exp (-r) := by
  have hr' : 0 < r := by linarith
  have ht : 4*(Q:ℝ) ≤ tol r*n := by
    rw [tol,inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hu : r*r^8 ≤ r^(k+1+16) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hr (by omega)
    linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ r^8 by positivity),
      hm.trans (loss_le _ _ _),show 0 ≤ r^(k+1+16) by positivity]
  have ha : 8*r^(k+1) ≤ tol r^2 * loss n k (Q+1) / 16 := by
    rw [tol,inv_pow,← pow_mul,inv_mul_eq_div,le_div_iff₀ (by norm_num),
      le_div_iff₀ (by positivity)]
    rw [pow_add _ (k+1)] at hm
    norm_num
    linarith
  have hb : 2*((Q:ℝ)+1) ≤ Real.exp (4*r) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith
  have hc : (n:ℝ)^(2*Q) ≤ Real.exp (2*r^(k+1)) := by
    have hx := mul_le_mul hq hl (Real.log_nonneg (by exact_mod_cast hn)) hr'.le
    nth_rw 1 [← Real.exp_log (by positivity : (0:ℝ)<n)]
    rw [← Real.exp_nat_mul,Real.exp_le_exp,pow_succ']
    push_cast
    linarith
  refine (rows_bound hk hn (tol_pos hr') (tol_le hr) ht).trans ?_
  rw [show ((Q:ℝ)+1) * (n:ℝ)^(2*Q) * (2 * Real.exp (-(tol r ^ 2 * loss n k (Q+1))/16)) =
    (2*((Q:ℝ)+1)*(n:ℝ)^(2*Q)) * Real.exp (-(tol r ^ 2 * loss n k (Q+1))/16) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hb hc (by positivity) (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [le_self_pow₀ hr (show k+1 ≠ 0 by omega)])

theorem rows_whp (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1) :
    WHP k (fun n H => Rows H (cutoff k β n) (tol (scale k n))) := by
  apply WHP.of_exponential (scale_top hk)
  filter_upwards [cutoff_loss hk hb hb' 1 128 (k+1+16),
    cutoff_add hk hb hb' 0,log_le_scale hk,
    (scale_top hk).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with n hm hc hl hr hn
  exact rows_good hk hn hr (by simpa using hc) hl hm

end
end Typical.Extensions
