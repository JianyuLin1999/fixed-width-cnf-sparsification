import SimultaneousMixing
import AdaptiveAvoidance

/-!
# Coefficient entropy and truncation at a fixed fraction of the logarithmic scale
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


theorem bill_tilt (hx : 0 < x) (hx' : x ≤ 4) (ht : t ≤ j) :
    bill j t ≤ Real.exp ((t:ℝ)*Real.log (4/x)+j*x) := by
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ x+1 by positivity) (Real.add_one_le_exp x) j)
      (show 0 ≤ (4/x)^t by positivity))
  rw [add_pow, mul_sum]
  have hu (s) (hs : s ∈ range (t+1)) :
      (j.choose s:ℝ)*4^s ≤ (4/x)^t * (x^s*1^(j-s)*(j.choose s:ℝ)) := by
    have h := pow_le_pow_right₀ ((one_le_div hx).mpr hx') (Nat.le_of_lt_succ (mem_range.mp hs))
    apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
    rw [one_pow,div_pow]
    exact le_of_eq (by field_simp)
  apply (sum_le_sum hu).trans
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)

theorem small_bill (hc : 0 < c) (hc' : c < 1) (hη : 0 < η) :
    ∃ θ, 0 < θ ∧ θ < η ∧ ∀ R : ℝ, 0 ≤ R → ∀ t j : ℕ, t ≤ j → (t:ℝ) ≤ θ*R →
      (j:ℝ) ≤ 2*R → bill j t ≤ Real.exp (c/16*R) := by
  let x := c/64
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 4 := by unfold x;linarith
  have hp := Real.log_pos ((one_lt_div hx).mpr hx')
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (lt_min hη (show 0 < c/32/Real.log (4/x) by positivity))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp hθ'
  refine ⟨θ,hθ,ht₁,?_⟩
  intro R hr t j ht htt hj
  apply (bill_tilt hx hx'.le ht).trans
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hp).mp ht₂).le hr
  have hh := mul_le_mul_of_nonneg_right htt hp.le
  have hd := mul_le_mul_of_nonneg_right hj hx.le
  unfold x at he hh hd ⊢
  linarith only [he,hh,hd]

theorem truncation_scale (hh : 0 < h) (hθ : 0 < θ) :
    ∃ ρ, 0 < ρ ∧ ∀ᶠ n in atTop,
      ρ*scale 2 n ≤ (cutoff 2 (2*ρ) n:ℝ) ∧ h*cutoff 2 (2*ρ) n+h ≤ cutoff 2 θ n := by
  let ρ := θ/(4*h)
  have hp : 0 < ρ := by unfold ρ; positivity
  have he : (h:ℝ)*(2*ρ) = θ/2 := by unfold ρ; field_simp; norm_num
  refine ⟨ρ,hp,?_⟩
  filter_upwards [((scale_top (le_refl 2)).const_mul_atTop hp).eventually_ge_atTop 1,
    ((scale_top (le_refl 2)).const_mul_atTop (half_pos hθ)).eventually_ge_atTop (h:ℝ),
    (scale_top (le_refl 2)).eventually_gt_atTop 0] with n hr ht hr'
  have hx : (2*ρ)*scale 2 n < (cutoff 2 (2*ρ) n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by linarith, Nat.le_floor ?_⟩
  have hu : (cutoff 2 (2*ρ) n:ℝ) ≤ 2*ρ*scale 2 n := Nat.floor_le (by positivity)
  rw [Nat.cast_add,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg h),congrArg (· * scale 2 n) he]

theorem Mixed.weaken (hm : Mixed H A h t d) (hs : s ≤ t) : Mixed H A h s d :=
  fun _ hi => hm _ (hi.trans hs)

end
end Typical.Survival
