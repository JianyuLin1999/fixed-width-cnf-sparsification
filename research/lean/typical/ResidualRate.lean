import PricedBound

/-!
# Absorbing the trace errors into exponential accuracy
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}


def prefactor (h : ℕ) : ℝ := 2*h*(2^h+1)*(2*(2^h+1))^h*9

theorem residual_rate (h : ℕ) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ j t : ℕ, (j:ℝ) ≤ 2*scale 2 n →
      bill j t ≤ Real.exp (c/16*scale 2 n) →
      residual h j t (price c (scale 2 n)) ≤ price (c/2) (scale 2 n) := by
  filter_upwards [margin (le_refl 2) (show 0 < c/4 by positivity)
    (prefactor h) (h+1),(scale_top (le_refl 2)).eventually_gt_atTop 0]
    with n hv hs j t hj hb
  let R := scale 2 n
  have hr : 0 < R := hs
  have h₀ : 0 ≤ bill j t := zero_le_one.trans (bill_one _ _)
  have hd := price_pos c R
  change residual h j t (price c R) ≤ price (c/2) R
  calc
    _ ≤ (2*R)*(h*((2^h+1)*((2*R*(2^h+1))^h*
          (9*Real.exp (c/16*R)^4*price c R)))) := by
      unfold residual leakage addition passing
      gcongr
    _ = prefactor h * R^(h+1) * (Real.exp (c/16*R)^4*price c R) := by
      unfold prefactor
      rw [show 2*R*(2^h+1) = 2*(2^h+1)*R by ring,mul_pow,pow_succ]
      ring
    _ ≤ Real.exp (c/4*R) * (Real.exp (c/16*R)^4*price c R) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by
      rw [price,price,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      congr 1
      push_cast
      ring

theorem scale_fits : ∀ᶠ n in atTop, 2*scale 2 n ≤ (n:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (scale_small (le_refl 2)).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with n hn ht
  linarith [(div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp ht]

theorem rank_paid (h : ℕ) (hc' : c < 1) :
    ∀ᶠ n in atTop, ∀ j : ℕ, scale 2 n ≤ j →
      ((h:ℝ)+1)*(2*Real.exp (-2*j)) ≤ price c (scale 2 n) := by
  filter_upwards [rank_payment ((h+1)*2) hc'] with n h j hj
  have e := h j hj
  push_cast at e
  rwa [← mul_assoc]

end
end Typical.Survival
