import SmallTest
import LinkRate

/-!
# Choosing the exponent margins for short conditioned samples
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


def large (c : ℝ) (n : ℕ) := Real.exp (c*scale 2 n)
theorem large_pos (c : ℝ) (n : ℕ) : 0 < large c n := Real.exp_pos _

structure Margins (n j t h : ℕ) (β γ σ Z : ℝ) : Prop where
  size : 0 < n
  level : t+1 ≤ j
  positive : 0 < t
  lower : 1 ≤ scale 2 n
  upper : (j:ℝ) ≤ 2*scale 2 n
  shorter : (t:ℝ) ≤ scale 2 n
  secant : divided 2 β γ = (1-σ)*2
  first : (↑(t+1:ℕ):ℝ) ≤ β*scale 2 n
  last : (j:ℝ) ≤ γ*scale 2 n
  big : 256 ≤ Z
  small : Z^32 ≤ n
  var : Z^14 ≤ Real.exp (σ*Real.log n)
  poly : 16*scale 2 n^4 ≤ Z
  tests : 40*h*scale 2 n^(h+1) ≤ Z
  edges : ((2:ℝ)^t)^(h+2) ≤ Z

theorem margin_exists (h : ℕ) (hg : 1 < γ) (hg' : γ < 2) :
    ∃ β σ c η, 0 < c ∧ c < 1 ∧ 0 < η ∧ η < 1 ∧
      ∀ᶠ n in atTop, Margins n (sizeAt 2 γ n) (cutoff 2 η n) h β γ σ (large c n) := by
  have hk : 2 ≤ 2 := le_rfl
  have hg₀ : 0 < γ := by linarith
  obtain ⟨β,hβ,hβ',hD⟩ := Escape.choose_prefix (by decide : 0 < 2) hg₀ (by simpa using hg')
  let σ := 1-divided 2 β γ/2
  have hσ : 0 < σ := by norm_num at hD; unfold σ; linarith
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min zero_lt_one (lt_min (div_pos log2_pos
    (show (0:ℝ)<32 by norm_num)) (show 0 < σ*Real.log 2/14 by have := log2_pos; positivity)))
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hc'
  obtain ⟨hc₃,hc₄⟩ := lt_min_iff.mp hc₂
  have hp : 0 < ((↑(h+2:ℕ):ℝ)*Real.log 2) := by have := log2_pos; positivity
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min hβ (div_pos hc hp))
  obtain ⟨hη₁,hη₂⟩ := lt_min_iff.mp hη'
  have hη₃ := hη₁.trans hβ'
  refine ⟨β,σ,c,η,hc,hc₁,hη,hη₃,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),(scale_top hk).eventually_ge_atTop 1,
    sizes hk hg hg'.le hβ', cutoff_add hk hη hη₁ 1,
    ((scale_top hk).const_mul_atTop hη).eventually_ge_atTop 1,margin hk hc 256 0,
    margin hk hc 16 4,margin hk hc (40*h) (h+1)]
    with n hn hr hj ht ht' hl hu hv
  have hs : 0 < scale 2 n := by linarith
  have he : (cutoff 2 η n:ℝ) ≤ η*scale 2 n := Nat.floor_le (by positivity)
  have hp' : 1 ≤ cutoff 2 η n := Nat.le_floor (by simpa using ht')
  refine ⟨hn,(Nat.le_floor ht).trans hj.2.1,hp',hr,hj.2.2.2,
    he.trans (mul_le_of_le_one_left hs.le hη₃.le),by unfold σ;ring,ht,
    (Nat.cast_le.mpr hj.2.2.1).trans (Nat.floor_le (by positivity)),
    by simpa only [large,pow_zero,mul_one] using hl,?_,?_,hu,hv,?_⟩
  · rw [large,← Real.exp_nat_mul,← Real.exp_log (by positivity : (0:ℝ)<n),
      ← graph_log hn,Real.exp_le_exp]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hc₃.le hs.le]
  · rw [large,← Real.exp_nat_mul,← graph_log hn,Real.exp_le_exp]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hc₄.le hs.le]
  · rw [large,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,
      ← Real.exp_nat_mul, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_right (le_of_lt ((lt_div_iff₀ hp).mp hη₂)) hs.le
    linarith only [hh,mul_le_mul_of_nonneg_right he hp.le]

end
end Typical.Survival
