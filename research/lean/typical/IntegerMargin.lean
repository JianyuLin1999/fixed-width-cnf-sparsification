import ForbiddenCover
import ThinnedWindow

/-!
# Matching the allowed forbidden mass to the layer error
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}
open Trim Face Escape
variable {δ ξ ε α : ℝ} {M N : ℕ} {W : Dictionary n}


theorem piece_margin (h : ℕ) (hξ : ξ < a-(h:ℝ)*Real.log 2) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, (M:ℝ) ≤ (n:ℝ)^h → ∀ j,
        (1+3*(M:ℝ))*threshold 2 a n j < price ξ (scale 2 n)*ideal n 2 0 j := by
  filter_upwards [margin (le_refl 2) (sub_pos.mpr hξ) 5 0,eventually_gt_atTop (0:ℕ)]
    with n hc hn M hm j
  rw [pow_zero,mul_one] at hc
  have hh : 1 ≤ (n:ℝ)^h := one_le_pow₀ (by exact_mod_cast hn)
  have he : (n:ℝ)^h = Real.exp (h*Real.log 2*scale 2 n) := by
    rw [mul_assoc,graph_log hn,Real.exp_nat_mul,Real.exp_log (by positivity)]
  unfold threshold price
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (ideal_pos hn _ _ _)
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (show 1+3*(M:ℝ) < 5*(n:ℝ)^h by linarith) (Real.exp_pos _))
  nth_rw 1 [he]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

theorem affordable (hδ : 0 < δ) (K m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ M, Buckets.norm m n M ≤ c →
      (M:ℝ) ≤ (n:ℝ)^(m+1) ∧ (M:ℝ)*K*scale 2 n^(m+1-1) ≤ δ*(n:ℝ)^(m+1) := by
  let c := min 1 (δ/((K:ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [(scale_top (le_refl 2)).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with n hr hn M hm
  have h₁ := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^(m+1))).mp hm
  have h₂ : c*(K:ℝ) ≤ δ := by
    have h := (le_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp
      (show c ≤ δ/((K:ℝ)+1) from min_le_right _ _)
    linarith
  refine ⟨(le_mul_of_one_le_right (Nat.cast_nonneg M)
    (one_le_pow₀ hr)).trans (h₁.trans (mul_le_of_le_one_left (by positivity) (min_le_left _ _))),?_⟩
  rw [Nat.add_sub_cancel,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end
end Typical.Links
