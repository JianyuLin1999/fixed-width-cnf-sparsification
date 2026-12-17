import AbsoluteTail

/-!
# A first-order lower bound valid down to zero price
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


def Guarantees (h j : ℕ) (K δ : ℝ) (H : Graph n 2) :=
  ∀ F : Finset (Point n), Ranked h F → tick F j ≤ δ*j →
    Real.exp (-expense j K (tick F j)) * (layer j H).card ≤
      ((avoids (layer j H) F).card:ℝ)

theorem capped_expense (hj : (4:ℝ) ≤ j) (hj' : (j:ℝ) ≤ 2*R)
    (hK : 0 ≤ K) (hc : 0 < c) (hp : 0 ≤ M) (hm : M ≤ δ*j) (hd : δ ≤ 1/2)
    (ht : δ ≤ c/(4*(1+K))) : expense j K M ≤ c/2*R := by
  have h₁ : M+1 ≤ j := by nlinarith
  have h₂ : 0 < (j:ℝ) := by linarith
  have h₃ : K*M*(M+1)/j ≤ K*M :=
    (div_le_iff₀ h₂).mpr (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₄ := (le_div_iff₀ (by positivity)).mp ht
  apply le_trans (b:=(1+K)*(δ*j))
  · unfold expense
    linarith only [h₃,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+K)]
  linarith only [mul_le_mul_of_nonneg_right h₄ h₂.le,mul_le_mul_of_nonneg_left hj' hc.le]

theorem Precise.guarantees (hv : Precise h j Z H) (hz : 256 ≤ Z)
    (hn : 0 < n) (hj : (4:ℝ) ≤ j) (hj' : (j:ℝ) ≤ 2*scale 2 n) (hb : 8*Z⁻¹*j ≤ 1)
    (hp : LowerPrice h j K a c H) (hK : 0 ≤ K) (hc : 0 < c)
    (hd : δ ≤ 1/2) (ht : δ ≤ c/(4*(1+(K+4)))) (ha : δ ≤ a/2) (ha' : 1 ≤ a/2 * j)
    (hh : 4*scale 2 n^2 ≤ Real.exp (c/2*scale 2 n)) :
    Guarantees h j (K+4) δ H := by
  intro F hf hm
  have hj₀ : 0 < (j:ℝ) := by linarith
  have hnM : 0 ≤ tick F j := toll_nn (by positivity) _
  rcases le_total (4*j*tick F j) (1:ℝ) with hg|hg
  · have hZ : 0 < Z := by linarith
    refine le_trans ?_ (hv.first hz hn hf)
    exact mul_le_mul_of_nonneg_right (rare_absorb hj hK (by positivity) hb hnM hg) (by positivity)
  have hl : tick F j+1 ≤ a*j := by
    linarith only [hm,ha',mul_le_mul_of_nonneg_right ha hj₀.le]
  have he := capped_expense hj hj' (by linarith : 0 ≤ K+4) hc hnM hm hd ht
  refine le_trans ?_ (hp F hf _ le_rfl hl)
  exact mul_le_mul_of_nonneg_right (residual_absorb hj₀ hj' hnM hg hh he) (by positivity)

theorem uniform_lower (hh : 0 < h) (hg : 1 < γ) (hg' : γ < 2) :
    ∃ K δ, 0 < K ∧ 0 < δ ∧ WHP 2 fun n H => ∀ j : ℕ, scale 2 n ≤ j →
      (j:ℝ) ≤ γ*scale 2 n → Plentiful j H ∧ Guarantees h j K δ H := by
  obtain ⟨K,a,c,hK,ha,hc,hm⟩ := price_law hh hg hg'
  obtain ⟨b,hb,hw⟩ := precise_whp h hg hg'
  let δ := min (a/2) (min (1/2) (c/(4*(1+(K+4)))))
  refine ⟨K+4,δ,by linarith,by unfold δ;positivity,?_⟩
  apply (hm.and hw).mono
  filter_upwards [large_enough hb, margin (le_refl 2) (half_pos hc) 4 2,
    ((scale_top (le_refl 2)).const_mul_atTop (half_pos ha)).eventually_ge_atTop 1,
    (scale_top (le_refl 2)).eventually_ge_atTop 4,eventually_gt_atTop (0:ℕ)]
    with n h₁ h₂ h₃ h₄ hn H hH j hj hj'
  have hj₂ := hj'.trans (mul_le_mul_of_nonneg_right hg'.le (by linarith))
  obtain ⟨hu,hv⟩ := hH.1 j hj hj'
  obtain ⟨hl,hd,ht⟩ := (show δ ≤ a/2 ∧ δ ≤ 1/2 ∧ δ ≤ c/(4*(1+(K+4))) by
    rw [← le_min_iff,← le_min_iff])
  exact ⟨hu,(hH.2 _ hj hj').guarantees h₁.1 hn (h₄.trans hj) hj₂ (h₁.2 j hj₂)
    hv hK hc hd ht hl (h₃.trans (mul_le_mul_of_nonneg_left hj (half_pos ha).le)) h₂⟩

end
end Typical.Survival
