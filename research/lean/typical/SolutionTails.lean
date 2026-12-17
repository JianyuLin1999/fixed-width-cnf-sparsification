import SmallTail

/-!
# Exponentially small tails on both sides
-/
namespace Typical.Moments
open Finset Extensions Filter Induced Signal
open scoped Classical Topology
noncomputable section
variable {k n : ℕ} {γ β A D : ℝ}

theorem high_whp (hk : 2 ≤ k) (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ WHP k (fun n H =>
      ((tail (cutoff k γ n) H).card:ℝ) ≤ costTail k D n * (solutions (edges n k) H).card) := by
  obtain ⟨c,hc,h⟩ := largeTail_exponential hk hg
  let D := c/2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd,?_⟩
  have ht := ((scale_top hk).const_mul_atTop hd).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply WHP.of_exponential ht
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hp : 0 < costTail k D n := Real.exp_pos _
  refine le_trans (prob_mono ?_) ((hn _ hp).trans_eq ?_)
  · intro H hH
    exact mem_filter.mpr ⟨mem_univ _,not_le.mp (mem_fails.mp hH)⟩
  · rw [Real.rpow_def_of_pos (by positivity),costTail,← Real.exp_sub]
    change _ = Real.exp (-(D*scale k n*Real.log n))
    congr 1
    unfold D
    ring

theorem both_tails (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1) (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ WHP k (fun n H =>
      ((below (cutoff k β n) H).card:ℝ) + (tail (cutoff k γ n) H).card ≤
        costTail k D n * (solutions (edges n k) H).card) := by
  obtain ⟨d,hd,hh⟩ := below_whp hk hb hb'
  obtain ⟨e,he,hu⟩ := high_whp hk hg
  let D := min d e/2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  apply WHP.mono (hh.and hu)
  have ht := ((scale_top hk).const_mul_atTop hD).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually_ge_atTop (Real.log 2),(scale_top hk).eventually_gt_atTop 0,
    eventually_ge_atTop (1:ℕ)] with n hn hr hn' H hH
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn')
  have h₁ (z : ℝ) (hz : 2*D ≤ z) : costTail k z n ≤ costTail k D n/2 := by
    change Real.log 2 ≤ D*scale k n*Real.log n at hn
    rw [costTail,costTail,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_sub,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ scale k n * Real.log n by positivity)]
  apply (add_le_add hH.1 hH.2).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hd' : 2*D ≤ d := by unfold D; linarith [min_le_left d e]
  have he' : 2*D ≤ e := by unfold D; linarith [min_le_right d e]
  linarith [h₁ d hd',h₁ e he']

theorem cheap_tails (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1) (hg : 1 < γ) (A : ℝ) :
    WHP k (fun n H =>
      ((below (cutoff k β n) H).card:ℝ) + (tail (cutoff k γ n) H).card ≤
        price A (scale k n)/8 * (solutions (edges n k) H).card) := by
  obtain ⟨D,hD,hh⟩ := both_tails hk hb hb' hg
  apply hh.mono
  filter_upwards [tiny_tail hk hD A] with n hn H hH
  exact hH.trans (mul_le_mul_of_nonneg_right hn (by positivity))

end
end Typical.Moments
