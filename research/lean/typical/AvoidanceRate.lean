import TiltedBill

/-!
# Choosing the loss exponent and paying for the accumulated bias
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}
open Packing
variable {σ η z : ℝ}
variable {R ξ θ ρ p : ℝ}


theorem rate_parameters (ρ : ℝ) (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ p a, 0 < p ∧ 2*p < ξ ∧ 2*p < c/2 ∧ 0 < a ∧ a ≤ 1/2 ∧
      a ≤ Real.exp (-(c/ρ)) ∧ Real.exp (-p) ≤ 1-a := by
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min (half_pos hξ) (show 0 < c/4 by positivity))
  obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp hp'
  have he : 0 < 1-Real.exp (-p) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨a,ha,ha'⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ)<1/2) (lt_min (Real.exp_pos (-(c/ρ))) he))
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ha'
  obtain ⟨ha₃,ha₄⟩ := lt_min_iff.mp ha₂
  exact ⟨p,a,hp,by linarith,by linarith,ha,ha₁.le,ha₃.le,by linarith⟩

theorem fan_payment (hc : 0 < c) (hρ : 0 < ρ) (ha : 0 ≤ a)
    (ha' : a ≤ Real.exp (-(c/ρ))) (hu : ρ*R ≤ u) : a^u ≤ price c R := by
  apply (pow_le_pow_left₀ ha ha' u).trans
  rw [← Real.exp_nat_mul,price,Real.exp_le_exp]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hu hc.le]

theorem rank_payment (h : ℕ) (hc' : c < 1) :
    ∀ᶠ n in atTop, ∀ j : ℕ, scale 2 n ≤ j → h*Real.exp (-2*j) ≤ price c (scale 2 n) := by
  filter_upwards [margin (le_refl 2) (show 0 < 2-c by linarith) h 0] with n hp j hj
  rw [pow_zero,mul_one] at hp
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
  rw [← Real.exp_add,price,Real.exp_le_exp]
  linarith

theorem absorb (hp : 0 < p) (hp₁ : 2*p < ξ) (hp₂ : 2*p < c/2)
    (ha : Real.exp (-p) ≤ 1-a) :
    ∀ᶠ n in atTop, ∀ j t : ℕ, (j:ℝ) ≤ 2*scale 2 n →
    bill j t ≤ Real.exp (c/16*scale 2 n) →
    2*price ξ (scale 2 n) ≤ (1-a)^j - j*(10*bill j t^4*price c (scale 2 n)) := by
  filter_upwards [margin (le_refl 2) (sub_pos.mpr hp₁) 4 0,
    margin (le_refl 2) (show 0 < 3*c/4-2*p by linarith) 40 1,
    (scale_top (le_refl 2)).eventually_gt_atTop 0] with n hh hv hs j t hj hb
  let R := scale 2 n
  have he : price (2*p) R ≤ (1-a)^j := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le ha j)
    rw [← Real.exp_nat_mul,price,Real.exp_le_exp]
    unfold R
    linarith [mul_le_mul_of_nonneg_right hj hp.le]
  rw [pow_zero,mul_one] at hh
  rw [pow_one] at hv
  have h₁ : 4*price ξ R ≤ price (2*p) R := by
    apply (mul_le_mul_of_nonneg_right hh (price_pos _ _).le).trans_eq
    rw [price,price,← Real.exp_add]
    unfold R
    congr 1
    ring
  have h₂ : 2*(j*(10*bill j t^4*price c R)) ≤ price (2*p) R := by
    have h : 0 ≤ bill j t := zero_le_one.trans (bill_one _ _)
    have h₀ : 2*(j*(10*bill j t^4*price c R)) ≤
        (40*R)*(Real.exp (c/16*R)^4*price c R) := by
      have hz : 2*j*10 ≤ 40*R := by unfold R; linarith
      apply le_trans _ (mul_le_mul hz
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hb 4) (price_pos _ _).le)
        (mul_nonneg (by positivity) (price_pos _ _).le) (by unfold R; positivity))
      exact le_of_eq (by ring)
    apply h₀.trans
    apply (mul_le_mul_of_nonneg_right hv (mul_nonneg (by positivity) (price_pos _ _).le)).trans_eq
    rw [price,price,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    unfold R
    congr 1
    push_cast
    ring
  change 2*price ξ R ≤ (1-a)^j - j*(10*bill j t^4*price c R)
  linarith

end
end Typical.Survival
