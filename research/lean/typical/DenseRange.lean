import SubsetMean

/-!
# The overlap estimates hold on all linear-sized vertex sets
-/
namespace Typical.Dense
open Finset Extensions Moments Dependent Induced Signal Packing Filter
open scoped Classical Topology
noncomputable section
variable {n s j : ℕ} {c γ r : ℝ}

theorem fits_row (hn : 0 < n) (hc : 0 < c) (hs : c*n ≤ s) (hj : (j:ℝ) ≤ 2*r)
    (hr : 1 ≤ r) (h : 3072/c^2*r^5 ≤ n) :
    64*(n:ℝ)*(j+1) * Z s j ^ 2 ≤ 1 := by
  have hn' : (0:ℝ) < n := by positivity
  have hs' := (mul_pos hc hn').trans_le hs
  rw [Z,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,← pow_mul]
  calc
    _ ≤ 64*(n:ℝ)*(3*r)*(2*r)^4 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (pow_le_pow_left₀ (by positivity) hj _) (by positivity) (by positivity)
    _ ≤ (c*n)^2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
      linarith only [mul_le_mul_of_nonneg_right h hn'.le]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hs _

theorem fits_step (hc : 0 < c) (hs : c*n ≤ s) (hs' : 0 < s)
    (hj : (j:ℝ) ≤ 2*r) (hj' : (j:ℝ) ≤ γ*r)
    (h : 4 * Real.exp (Real.log 2/2) / c * r^2 * Real.exp (γ*Real.log 2/2*r) ≤ n) :
    Z s j * slope j ≤ 1 := by
  have hh : slope j ≤ Real.exp (Real.log 2/2) * Real.exp (γ*Real.log 2/2*r) := by
    rw [slope,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hj' Links.log2_pos.le]
  rw [Z,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  apply le_trans _ hs
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hj 2) hh
    (Real.exp_pos _).le (sq_nonneg _)).trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hc] at h
  linarith only [h]

theorem fits (hc : 0 < c) (hg : 1 < γ) (hg' : γ < 2) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, c*n ≤ (s:ℝ) → RangeOK n s (sizeAt 2 γ n) := by
  have hw : Room 2 (γ*Real.log 2/2) := Or.inr
    (by linarith only [mul_lt_mul_of_pos_right hg' Links.log2_pos])
  filter_upwards [sizes (le_refl 2) hg hg'.le zero_lt_one,
    (scale_top (le_refl 2)).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ),
    poly_small (le_refl 2) (8/c) 2,poly_small (le_refl 2) (3072/c^2) 5,
    room_exp (le_refl 2) hw (4 * Real.exp (Real.log 2/2) / c) 2]
    with n hj hr hn h₁ h₂ h₃ s hs
  let j := sizeAt 2 γ n
  have hs' : 0 < s := Nat.cast_pos.mp ((mul_pos hc (Nat.cast_pos.mpr hn)).trans_le hs)
  have hf : (j:ℝ) ≤ γ*scale 2 n := (Nat.cast_le.mpr hj.2.2.1).trans
    (Nat.floor_le (by positivity))
  have he : (j:ℝ)^2 ≤ 1/2 * s := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at h₁
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg j) hj.2.2.2 2,h₁,hs]
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj.1
  have hjl : j ≤ s := Nat.cast_le.mp (show (j:ℝ) ≤ s by nlinarith)
  exact ⟨hn,hs',hj.1,hjl,he,fits_step hc hs hs' hj.2.2.2 hf h₃,
    fits_row hn hc hs hj.2.2.2 hr h₂⟩

end
end Typical.Dense
