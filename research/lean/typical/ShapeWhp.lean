import LayerUpper

/-!
# The solution count and the upper tail on the logarithmic scale
-/
namespace Typical.Profile
open Finset Extensions Moments Packing Signal Induced Trim Filter
open scoped Classical Topology
noncomputable section
variable {k n : ℕ} {x y z γ ε : ℝ} {H : Graph n k}

theorem solutions_upper (hk : 2 ≤ k) (he : 0 < ε) :
    WHP k (fun n H => ((solutions (edges n k) H).card:ℝ) ≤
      sizeExp k (shape k 1+ε) n) := by
  apply (moderate_whp k).mono
  filter_upwards [eventually_ge_atTop 2,(scale_top hk).eventually_gt_atTop 0,
    ((scale_top hk).const_mul_atTop he).eventually_ge_atTop ((k:ℝ)+5)] with n hn hr hs H hH
  exact first_bound hk hn hr hs hH Subset.rfl
    (fun X _ => maximal hk (show 0 ≤ lowerPoint k n X.card by unfold lowerPoint; positivity))

theorem tail_upper (hk : 2 ≤ k) (hx : 1 < x) (hg : x < γ) (he : 0 < ε) :
    WHP k (fun n H => ((tail (cutoff k γ n) H).card:ℝ) ≤
      sizeExp k (shape k x+ε) n) := by
  apply (moderate_whp k).mono
  filter_upwards [eventually_ge_atTop 2,(scale_top hk).eventually_gt_atTop 0,
    ((scale_top hk).const_mul_atTop he).eventually_ge_atTop ((k:ℝ)+5),
    eventual_point hk hg] with n hn hr hs hpt H hH
  apply first_bound hk hn hr hs hH (filter_subset _ _)
  intro X hX
  rcases (hpt _ (mem_filter.mp hX).2).eq_or_lt with h|h
  · rw [h]
  exact (decreasing hk hx h).le

theorem no_large (hk : 2 ≤ k) (hg : boundary k < γ) :
    WHP k fun n H => tail (cutoff k γ n) H = ∅ := by
  obtain ⟨x,hx,hx'⟩ := exists_between hg
  have hh := decreasing hk (boundary_gt hk) hx
  rw [shape_boundary hk] at hh
  apply (tail_upper hk ((boundary_gt hk).trans hx) hx' (show 0 < -shape k x/2 by linarith)).mono
  filter_upwards [(speed_top hk).eventually_gt_atTop 0] with n hs H hH
  have he := hH.trans_lt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (show shape k x + -shape k x/2 < 0 by linarith) hs))
  have ht : (tail (cutoff k γ n) H).card < 1 := by exact_mod_cast he
  exact card_eq_zero.mp (by omega)


theorem factor (hk : 2 ≤ k) (h : x < y) (B : ℝ) :
    ∀ᶠ n in atTop, B*sizeExp k x n ≤ sizeExp k y n := by
  filter_upwards [(Real.tendsto_exp_atTop.comp
    ((speed_top hk).const_mul_atTop (sub_pos.mpr h))).eventually_ge_atTop B] with n hn
  change B ≤ Real.exp ((y-x)*speed k n) at hn
  apply (mul_le_mul_of_nonneg_right hn (show 0 ≤ sizeExp k x n from (Real.exp_pos _).le)).trans_eq
  rw [sizeExp,sizeExp,← Real.exp_add]
  congr 1
  ring

theorem solutions_lower (hk : 2 ≤ k) (he : 0 < ε) :
    WHP k (fun n H => sizeExp k (shape k 1-ε) n ≤ ((solutions (edges n k) H).card:ℝ)) := by
  have hl := plentiful_whp hk (show (0:ℝ)<1 by norm_num) (by norm_num) (by
    rw [divided_zero (by omega) (by norm_num),one_pow]
    exact_mod_cast (by omega : 1 < k))
  apply hl.mono
  filter_upwards [anchor_shape hk (γ:=1) zero_lt_one (show 0 < ε/2 by positivity),
    factor hk (show shape k 1-ε < shape k 1-ε/2 by linarith) 2] with n hs hf H hH
  have hp := hH _ (anchor_le k k 1 n)
  have ht : layer (sizeAt k 1 n) H ⊆ solutions (edges n k) H := filter_subset _ _
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  exact ((hf.trans hs).trans hp).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ht)) (by norm_num))

end
end Typical.Profile
