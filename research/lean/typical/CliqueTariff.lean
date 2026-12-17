import MenuPrices

/-!
# Sharp first-order minimax cost for arbitrary adaptive lists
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


def discount (h j : ℕ) : ℝ := 1-((h:ℝ)^2+1)/j

theorem Precise.cover_rate (hp : Precise h j Z H) (hz : 256 ≤ Z) (hb : 8*Z⁻¹*j ≤ 1)
    (hn : 0 < n) (hj : (h:ℝ)^2+1 ≤ j) (hh : h ≤ j) (hi : i ≤ h) :
    discount h j*unitPrice n j i * (layer i H).card ≤ j.choose i := by
  have hZ : 0 < Z := by linarith
  have hj' : 0 < (j:ℝ) := by nlinarith
  have hh' : 0 < j := Nat.cast_pos.mp hj'
  have hd : 0 ≤ discount h j := sub_nonneg.mpr ((div_le_one hj').mpr hj)
  have hd' : discount h j ≤ 1 := sub_le_self _ (by positivity)
  have hc : discount h j * (1+2*(Z^3)⁻¹) ≤ 1-(h:ℝ)^2/j := by
    have hv := (inv_cube hz).1
    have hg : 2*(Z^3)⁻¹ ≤ 1/j :=
      (le_div_iff₀ hj').mpr ((mul_le_mul_of_nonneg_right
        (show 2*(Z^3)⁻¹ ≤ 8*Z⁻¹ by linarith [show 0 ≤ Z⁻¹ by positivity]) hj'.le).trans hb)
    have ht := mul_le_of_le_one_left (by positivity : 0 ≤ 2*(Z^3)⁻¹) hd'
    rw [discount,add_div] at ht ⊢
    linarith only [hg,ht]
  have hu : 0 ≤ unitPrice n j i := by unfold unitPrice factor; positivity
  have hI := ideal_pos hn 2 0 i
  apply (mul_le_mul_of_nonneg_left (hp.1.fine hi (hi.trans hh) hn)
    (mul_nonneg hd hu)).trans
  rw [←mul_assoc,mul_right_comm (discount h j)]
  apply (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hc hu).trans (pin_discount n hh' (hi.trans hh) hi)) hI.le).trans
  rw [pinPrice,div_mul_cancel₀ _ hI.ne']

def Tariff (h j : ℕ) (K δ : ℝ) (H : Graph n 2) :=
  (layer j H).Nonempty ∧ Guarantees h j K δ H ∧
  ∀ v : ℕ → ℕ, ∃ F, Allowed h v H F ∧
    ((avoids (layer j H) F).card:ℝ) ≤ Real.exp (-(discount h j*quote n j v h))*(layer j H).card ∧
    (quote n j v h ≤ δ*j → ∀ G : Finset (Point n), Ranked h G →
      (∀ i, (G.filter (fun E => E.card = i)).card ≤ v i) →
        Real.exp (-expense j K (quote n j v h)) * (layer j H).card ≤
          ((avoids (layer j H) G).card:ℝ))

/-- The graph is sampled first. Layer, quotas and every forbidden set may
all depend on the sampled graph. The lower bound includes the empty list. -/
theorem tariff (hh : 0 < h) (hg : 1 < γ) (hg' : γ < 2) :
    ∃ K δ, 0 < K ∧ 0 < δ ∧ WHP 2 fun n H => ∀ j : ℕ, scale 2 n ≤ j →
      (j:ℝ) ≤ γ*scale 2 n → Tariff h j K δ H := by
  obtain ⟨K,δ,hK,hδ,hu⟩ := uniform_lower hh hg hg'
  obtain ⟨b,hb,hw⟩ := precise_whp h hg hg'
  refine ⟨K,δ,hK,hδ,(hu.and hw).mono ?_⟩
  filter_upwards [large_enough hb,(scale_top (le_refl 2)).eventually_ge_atTop ((h:ℝ)^2+1),
    (scale_top (le_refl 2)).eventually_ge_atTop h,eventually_gt_atTop (0:ℕ)]
    with n h₁ h₂ h₃ hn H hH j hj hj'
  have hnj : h ≤ j := by exact_mod_cast h₃.trans hj
  obtain ⟨hp,hr⟩ := hH.1 j hj hj'
  have he : (layer j H).Nonempty := by
    unfold Plentiful at hp
    apply card_pos.mp
    apply Nat.cast_pos (α:=ℝ) |>.mp
    linarith [ideal_pos hn 2 0 j]
  refine ⟨he,hr,?_⟩
  intro v
  have hR : 0 < scale 2 n := by nlinarith
  have hL := h₁.2 j (hj'.trans (mul_le_mul_of_nonneg_right hg'.le hR.le))
  obtain ⟨F,hF,hg⟩ := menu_upper (Subset.refl (layer j H)) hnj (fun _ _ hi =>
    (hH.2 _ hj hj').cover_rate h₁.1 hL hn (h₂.trans hj) hnj hi) v
  refine ⟨F,hF,hg,?_⟩
  intro hv G hG hq
  have hbd := quote_bound hG hq j
  apply le_trans _ (hr G hG (hbd.trans hv))
  have ht : 0 ≤ tick G j := toll_nn (by positivity) _
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (expense_mono j hK.le ht hbd))) (by positivity)

end
end Typical.Survival
