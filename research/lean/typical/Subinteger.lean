import BucketWindow

/-!
# Explicit sublinear fractions of the integer piece budgets
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {m : ℕ} {c δ : ℝ} {err : ℕ → ℝ}

def pieceCount (m : ℕ) (c : ℝ) (n : ℕ) :=
  ⌈c*(n:ℝ)^(m+1)/scale 2 n^m⌉₊

theorem above_count (hc : constant m < c) : Above m (pieceCount m c) := by
  refine ⟨c-constant m,sub_pos.mpr hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),(scale_top (le_refl 2)).eventually_gt_atTop 0]
    with n hn hr
  rw [show constant m + (c-constant m) = c by ring,norm,le_div_iff₀ (by positivity),← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem vanishing_fraction (hm : 1 ≤ m) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (pieceCount m c n:ℝ)/(n:ℝ)^(m+1)) atTop (𝓝 0) := by
  have ht := (((tendsto_pow_atTop (by omega : m ≠ 0)).comp
    (scale_top (le_refl 2))).inv_tendsto_atTop.const_mul c).add
    ((tendsto_pow_atTop (by omega : m+1 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop
  rw [mul_zero,zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),(scale_top (le_refl 2)).eventually_gt_atTop 0]
    with n hn hr
  have hv : (pieceCount m c n:ℝ) ≤ c*(n:ℝ)^(m+1)/scale 2 n^m+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  apply (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ (n:ℝ)^(m+1))).trans_eq
  change _ = c*(scale 2 n^m)⁻¹+((n:ℝ)^(m+1))⁻¹
  field_simp

theorem subinteger (hm : 1 ≤ m) (hc : constant m < c)
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Sharp 2 (pieceCount m c) err (Links.ratio (m+1)^2) ∧
    Tendsto (fun n : ℕ => (pieceCount m c n:ℝ)/(n:ℝ)^(m+1)) atTop (𝓝 0) := by
  have hp : 0 < c := lt_of_le_of_lt (by unfold constant; positivity) hc
  have ht := vanishing_fraction hm hp
  refine ⟨integer_plateau hm (above_count hc) ?_ hd he,ht⟩
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_gt_atTop (0:ℕ)]
    with n hs hn
  have hh := (div_lt_one (by positivity : 0 < (n:ℝ)^(m+1))).mp hs
  exact_mod_cast hh.le

/-- At the second integer, every fixed constant strictly above one half
suffices in front of n²/log₂ n. No assertion of necessity for that
constant is made. -/
theorem second (hc : 1/2 < c) :
    Sharp 2 (pieceCount 1 c) (fun _ => 0) (1/16) := by
  have h : constant 1 < c := by norm_num [constant] at *;exact hc
  have ht := (subinteger (le_refl 1) h (by norm_num : (0:ℝ)<1)
    (err:=fun _ => 0) (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)).1
  norm_num [Links.ratio] at ht ⊢
  exact ht

end
end Typical.Buckets
