import MinimaxDeletion

/-!
# The uniform adaptive deletion theorem in a random graph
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


theorem sharp_deletion (hg : 1 < γ) (hg' : γ < 2) :
    ∃ δ c, 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧ WHP 2 fun n H => ∀ j : ℕ,
      scale 2 n ≤ j → (j:ℝ) ≤ γ*scale 2 n → EdgeProfile j δ c H := by
  obtain ⟨δ,c,hδ,hc,hδ₁,hδ₂,hM⟩ := edge_envelope hg hg'
  obtain ⟨b,hb,hP⟩ := precise_whp 2 hg hg'
  let a := min b (c/4)
  have ha : 0 < a := lt_min hb (by positivity)
  refine ⟨δ,a,hδ,hδ₁,ha,(hM.and hP).mono ?_⟩
  filter_upwards [(scale_top (le_refl 2)).eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ),
    large_enough hb,large_enough ha] with n h₀ hn h₁ h₂ H hH j hj hj'
  have hr : 0 ≤ scale 2 n := by linarith
  obtain ⟨hu,hv⟩ := hH.1 _ hj hj'
  refine combined_prices hn hr (by exact_mod_cast h₀.trans hj)
    (hj'.trans (mul_le_mul_of_nonneg_right hg'.le hr)) hu hv (hH.2 _ hj hj')
    h₁.1 hδ₁ hδ₂ ?_ ha (by linarith [show a ≤ c/4 from min_le_right _ _]) ?_
  · rw [large,←Real.exp_neg]
    exact decay_mono hr (min_le_left b _)
  rw [price,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (32:ℝ) ≤ 256) h₂.1)

theorem LawAt.area (hw : LawAt j e p x) (hp : 0 ≤ p) (hu : p*j ≤ 1/4)
    (he : e*j ≤ 1/8) (_he' : 0 ≤ e) :
    |Real.log x + j*Survival.area (p*j)| ≤ 2 := by
  refine hw.2.2.1.trans ?_
  have h₁ : 0 ≤ p*j := by positivity
  have h₂ := mul_le_mul he hu h₁ (by norm_num)
  unfold precision
  linarith only [h₂,hu,pow_le_pow_left₀ h₁ hu 2]

theorem uniform_curve (hg : 1 < γ) (hg' : γ < 2) :
    ∃ δ, 0 < δ ∧ WHP 2 fun n H => ∀ j : ℕ, scale 2 n ≤ j →
      (j:ℝ) ≤ γ*scale 2 n → ∀ m : ℕ, available n m*j ≤ δ →
        0 < survivor H j m ∧ |Real.log (survivor H j m) + j*area (available n m*j)| ≤ 2 := by
  obtain ⟨δ,c,hδ,hδ',hc,hw⟩ := sharp_deletion hg hg'
  refine ⟨δ,hδ,hw.mono ?_⟩
  filter_upwards [large_enough hc,(scale_top (le_refl 2)).eventually_ge_atTop 0]
    with n h₁ h₂ H hH j hj hj' m hm
  have he := h₁.2 j (hj'.trans (mul_le_mul_of_nonneg_right hg'.le h₂))
  have hx := (hH _ hj hj').2.1 m hm
  refine ⟨hx.1,hx.area (by unfold available;positivity) (hm.trans hδ') ?_ (price_pos _ _).le⟩
  rw [price,Real.exp_neg]
  unfold large at he
  linarith only [he]

end
end Typical.Survival
