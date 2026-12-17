import AvoidanceRate

/-!
# Simultaneous resilience to arbitrary forbidden sets of every fixed rank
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
variable {δ : ℝ}

def Resilient (h j : ℕ) (ξ δ : ℝ) (H : Graph n 2) : Prop :=
  ∀ F : Finset (Point n), Uniform F h →
    (F.card:ℝ)*scale 2 n^(h-1) ≤ δ*(n:ℝ)^h →
    price ξ (scale 2 n)*ideal n 2 0 j ≤ ((avoids (layer j H) F).card:ℝ)

theorem count_resilient (hn : 0 < n) (hj : 1 ≤ j) (hh : 0 < h)
    (hj' : (j:ℝ) ≤ 2*scale 2 n) (hp : Plentiful j H)
    (ha : 0 < a) (ha' : a ≤ 1/2) (hm : Mixed H (layer j H) h t d)
    (hd : 0 ≤ d) (ht : h*u+h ≤ t) (ht' : t ≤ j)
    (hu : a^u ≤ d) (he : h*Real.exp (-2*j) ≤ d)
    (hl : 2*price ξ (scale 2 n) ≤ (1-a)^j - j*(10*bill j t^4*d)) :
    Resilient h j ξ (threshold h a / 2^(h-1)) H := by
  intro F hf hF
  have hh' : (F.card:ℝ)*(j:ℝ)^(h-1) ≤ threshold h a * (n:ℝ)^h := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj' _)
      (Nat.cast_nonneg _)).trans
    rw [mul_pow,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ (2:ℝ)^(h-1))).trans_eq
      (by field_simp)
  apply le_trans _ (finite hn (uniform_layer H _) hj hh hf ha ha' hd hm ht ht' hu he hh')
  exact (mul_le_mul_of_nonneg_left hp (price_pos _ _).le).trans
    (by rw [← mul_assoc,mul_comm _ (2:ℝ)]; exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))

/-- All the choices of the list, and all the layers in the interval,
are simultaneous. No sparsity or degree condition is imposed locally. -/
theorem resilience (hh : 0 < h) (hg : 1 < γ) (hg' : γ < 2) (hξ : 0 < ξ) :
    ∃ δ, 0 < δ ∧ WHP 2 fun n H => ∀ j : ℕ, scale 2 n ≤ j →
      (j:ℝ) ≤ γ*scale 2 n → Resilient h j ξ δ H := by
  obtain ⟨c,η,hc,hc',hη,hη',hm⟩ := simultaneous h hg hg'
  obtain ⟨θ,hθ,hθ',hb⟩ := small_bill hc hc' hη
  obtain ⟨ρ,hρ,ht⟩ := truncation_scale hh hθ
  obtain ⟨p,a,hp,hp₁,hp₂,ha,ha',ha₁,ha₂⟩ := rate_parameters ρ hc hξ
  refine ⟨threshold h a / 2^(h-1),div_pos (threshold_pos hh ha) (by positivity),?_⟩
  apply hm.mono
  filter_upwards [ht,rank_payment h hc',absorb hp hp₁ hp₂ ha₂,
    (scale_top (le_refl 2)).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with n hT hx hL hr hn H hH j hj hj'
  have hr' : 0 < scale 2 n := by linarith
  have hj₁ : 1 ≤ j := by exact_mod_cast hr.trans hj
  have hj₂ := hj'.trans (mul_le_mul_of_nonneg_right hg'.le hr'.le)
  have hj₃ : cutoff 2 η n+1 ≤ j := by
    have h : (cutoff 2 η n:ℝ) ≤ η*scale 2 n := Nat.floor_le (by positivity)
    exact Nat.cast_lt (α:=ℝ) |>.mp (h.trans_lt ((mul_lt_of_lt_one_left hr' hη').trans_le hj))
  have hlow : cutoff 2 θ n ≤ cutoff 2 η n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hθ'.le hr'.le)
  have hlow' : cutoff 2 θ n ≤ j := by omega
  have hbill := hb _ hr'.le _ _ hlow' (Nat.floor_le (by positivity)) hj₂
  obtain ⟨h₁,h₂⟩ := hH j (Nat.le_floor hj') hj₃
  exact count_resilient hn hj₁ hh hj₂ h₁ ha ha' (h₂.weaken hlow) (price_pos _ _).le
    hT.2 hlow' (fan_payment hc hρ ha.le ha₁ hT.1) (hx _ hj) (hL _ _ hj₂ hbill)

theorem layer_resilience (hh : 0 < h) (hg : 1 < γ) (hg' : γ < 2) (hξ : 0 < ξ) :
    ∃ δ, 0 < δ ∧ WHP 2 fun n H => Resilient h (sizeAt 2 γ n) ξ δ H := by
  obtain ⟨δ,hδ,hw⟩ := resilience hh hg hg' hξ
  refine ⟨δ,hδ,hw.mono ?_⟩
  filter_upwards [anchor_lower (le_refl 2) (by decide : 0 < 2) hg,
    (scale_top (le_refl 2)).eventually_gt_atTop 0] with n h hr H hH
  rw [one_mul] at h
  exact hH _ h ((Nat.cast_le.mpr (anchor_le 2 2 γ n)).trans (Nat.floor_le
    (mul_nonneg (by linarith) hr.le)))

end
end Typical.Survival
