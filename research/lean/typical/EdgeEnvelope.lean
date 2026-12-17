import PaletteAttack

/-!
# Simultaneous upper and lower estimates for adaptive pair deletion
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
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


def Colorable (j : ℕ) (c : ℝ) (H : Graph n 2) :=
  ∀ k m : ℕ, 0 < k → (n:ℝ)^2/4/k ≤ m+1 →
    ∃ G ⊆ layer 2 H, G.card ≤ m ∧ ((avoids (layer j H) G).card:ℝ) ≤
      (envelope 1 (1/(k:ℝ)) j + price c (scale 2 n))*(layer j H).card

theorem colorable (hg : 1 < γ) (hg' : γ < 2) :
    ∃ c, 0 < c ∧ WHP 2 fun n H => ∀ j : ℕ, scale 2 n ≤ j →
      (j:ℝ) ≤ γ*scale 2 n → Colorable j c H := by
  obtain ⟨b,hb,hw⟩ := precise_whp 2 hg hg'
  let a := min b (Real.log 2)
  have ha : 0 < a := lt_min hb (Real.log_pos (by norm_num))
  refine ⟨a/2,half_pos ha,hw.mono ?_⟩
  filter_upwards [margin (le_refl 2) (half_pos ha) 64 2,
    (scale_top (le_refl 2)).eventually_ge_atTop 2,large_enough ha,eventually_gt_atTop (0:ℕ)]
    with n h₁ h₂ hz hn H hH j hj hj' k m hk hm
  have h₀ : 0 < scale 2 n := by linarith
  have h₃ : large a n ≤ (n:ℝ) := by
    rw [large,← Real.le_log_iff_exp_le (by positivity),←graph_log hn]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) h₀.le
  have h₄ : large a n ≤ large b n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) h₀.le)
  have h₅ : 2 ≤ j := by exact_mod_cast h₂.trans hj
  have hZ : 0 < large a n := Real.exp_pos _
  have hp := (hH _ hj hj').relax hn hZ h₄
  obtain ⟨G,hG,hM,hg⟩ := hp.color_attack hz.1 h₃ hn h₅ hk hm
  refine ⟨G,hG,hM,hg.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity))⟩
  rw [div_le_iff₀ hZ,price,large,←Real.exp_add,show -(a/2*scale 2 n)+a*scale 2 n =
    a/2*scale 2 n by ring]
  have he := hj'.trans (mul_le_mul_of_nonneg_right hg'.le h₀.le)
  apply le_trans _ h₁
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) he 2]

theorem decay_mono (hr : 0 ≤ R) (hc : c ≤ a) : price a R ≤ price c R :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc hr))

theorem edge_envelope (hg : 1 < γ) (hg' : γ < 2) :
    ∃ δ c, 0 < δ ∧ 0 < c ∧ δ ≤ 1/4 ∧ 16*δ ≤ c ∧ WHP 2 fun n H => ∀ j : ℕ,
      scale 2 n ≤ j → (j:ℝ) ≤ γ*scale 2 n → Moon j δ c H ∧ Colorable j c H := by
  obtain ⟨δ,a,hδ,ha,hu⟩ := moon_moser hg hg'
  obtain ⟨b,hb,hv⟩ := colorable hg hg'
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  let x := min δ (min (1/4) (c/16))
  have hx : x ≤ δ := min_le_left _ _
  have hy : x ≤ 1/4 ∧ x ≤ c/16 := le_min_iff.mp (min_le_right _ _)
  refine ⟨x,c,by unfold x;positivity,hc,hy.1,by linarith [hy.2],(hu.and hv).mono ?_⟩
  filter_upwards [(scale_top (le_refl 2)).eventually_ge_atTop 0] with n hr H hH j hj hj'
  obtain ⟨he,hl⟩ := hH.1 j hj hj'
  refine ⟨⟨he,?_⟩,?_⟩
  · intro F hf hp
    exact (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl
      (decay_mono hr (min_le_left a b))) (Nat.cast_nonneg _)).trans (hl F hf (hp.trans hx))
  intro k m hk hm
  obtain ⟨G,hG,hc,hp⟩ := hH.2 j hj hj' k m hk hm
  exact ⟨G,hG,hc,hp.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (decay_mono hr (min_le_right a b))) (Nat.cast_nonneg _))⟩

end
end Typical.Survival
