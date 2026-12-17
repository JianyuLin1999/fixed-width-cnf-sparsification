import ResidualRate

/-!
# Simultaneous control in every subcritical logarithmic layer
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}


def LowerPrice (h j : ℕ) (K δ c : ℝ) (H : Graph n 2) :=
  ∀ F : Finset (Point n), Ranked h F → ∀ M : ℝ, tick F j ≤ M → M+1 ≤ δ*j →
    (Real.exp (-(M+K*M*(M+1)/j))-price c (scale 2 n)) * (layer j H).card ≤
      ((avoids (layer j H) F).card:ℝ)

theorem price_law (hh : 0 < h) (hg : 1 < γ) (hg' : γ < 2) :
    ∃ K δ c, 0 ≤ K ∧ 0 < δ ∧ 0 < c ∧ WHP 2 fun n H => ∀ j : ℕ, scale 2 n ≤ j →
      (j:ℝ) ≤ γ*scale 2 n → Plentiful j H ∧ LowerPrice h j K δ c H := by
  have h₂h : 0 < 2*h := by omega
  obtain ⟨c,η,hc,hc',hη,hη',hm⟩ := simultaneous (2*h) hg hg'
  obtain ⟨θ,hθ,hθ',hb⟩ := small_bill hc hc' hη
  obtain ⟨ρ,hρ,ht⟩ := truncation_scale h₂h hθ
  obtain ⟨_,a,_,_,_,ha,ha',ha₁,_⟩ := rate_parameters ρ hc zero_lt_one
  refine ⟨loss h a,tolerance h a,c/2,loss_nn h ha,tolerance_pos h ha,half_pos hc,?_⟩
  apply hm.mono
  filter_upwards [ht,rank_paid (2*h) hc',residual_rate (2*h) hc,scale_fits,
    (scale_top (le_refl 2)).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with n hT hx hL hfit hr hn H hH j hj hj'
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
  refine ⟨h₁,?_⟩
  intro F hf M hM hB
  have hjn : j ≤ n := by exact_mod_cast hj₂.trans hfit
  apply le_trans _ (priced hn (uniform_layer H _) hj₁ hjn hh hf ha ha' (price_pos _ _).le
    (h₂.weaken hlow) hlow' hT.2 (fan_payment hc hρ ha.le ha₁ hT.1) (hx _ hj) hM hB)
  exact mul_le_mul_of_nonneg_right (sub_le_sub le_rfl (hL _ _ hj₂ hbill)) (by positivity)

end
end Typical.Survival
