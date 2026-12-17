import CliqueDensityFinite

/-!
# Paying for polynomial tests at two truncation scales
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


theorem edge_decay (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ j t : ℕ, (j:ℝ) ≤ 2*scale 2 n →
      bill j t ≤ Real.exp (c/16*scale 2 n) →
      edgeError j t (price c (scale 2 n)) ≤ price (c/2) (scale 2 n) := by
  filter_upwards [margin (le_refl 2) (show 0 < 3*c/16 by positivity)
    6720 3,(scale_top (le_refl 2)).eventually_gt_atTop 0]
    with n hv hs j t hj hb
  let R := scale 2 n
  have hr : 0 < R := hs
  have h₀ : 0 ≤ bill j t := zero_le_one.trans (bill_one _ _)
  have hd := price_pos c R
  change edgeError j t (price c R) ≤ price (c/2) R
  calc
    _ ≤ 5*(2*R)^3*(42*Real.exp (c/16*R)^4*(4*Real.exp (c/16*R)*price c R)) := by
      unfold edgeError defect
      gcongr
    _ = 6720*R^3*(Real.exp (c/16*R)^5*price c R) := by ring
    _ ≤ Real.exp (3*c/16*R)*(Real.exp (c/16*R)^5*price c R) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by
      rw [price,price,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      congr 1
      push_cast
      ring

theorem finer_scale (hθ : 0 < θ) (ha : 0 < a) :
    ∃ z, 0 < z ∧ ∀ᶠ n in atTop, z*scale 2 n ≤ (cutoff 2 (2*z) n:ℝ) ∧
      cutoff 2 (2*z) n ≤ cutoff 2 θ n ∧
      ∀ j : ℕ, scale 2 n ≤ j → 16*(cutoff 2 (2*z) n:ℝ) ≤ a*j := by
  let z := min (θ/2) (a/32)
  have hz : 0 < z := by unfold z; positivity
  have ht : z ≤ θ/2 := min_le_left _ _
  have ha' : z ≤ a/32 := min_le_right _ _
  refine ⟨z,hz,?_⟩
  filter_upwards [((scale_top (le_refl 2)).const_mul_atTop hz).eventually_ge_atTop 1,
    (scale_top (le_refl 2)).eventually_gt_atTop 0] with n h hr
  have hw : (2*z)*scale 2 n < (cutoff 2 (2*z) n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by linarith,Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hr.le),?_⟩
  intro j hj
  have he : (cutoff 2 (2*z) n:ℝ) ≤ 2*z*scale 2 n := Nat.floor_le (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right ha' hr.le,mul_le_mul_of_nonneg_left hj ha.le]

theorem curve_full (ha : Uniform A j) (F : Finset (Point n)) :
    curve A F j = ((avoids A F).card:ℝ)/A.card := by
  rw [curve,law_full ha,avg]
  unfold val
  rw [flag_sum]
  rfl

end
end Typical.Survival
