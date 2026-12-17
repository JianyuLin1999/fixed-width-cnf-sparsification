import EdgeDecay

/-!
# A simultaneous Moon–Moser lower envelope for the number of surviving cliques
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


def Moon (j : ℕ) (δ c : ℝ) (H : Graph n 2) :=
  (layer j H).Nonempty ∧ ∀ F : Finset (Point n), Uniform F 2 → edgeRate F*j ≤ δ →
    (envelope 1 (edgeRate F) j - price c (scale 2 n)) * (layer j H).card ≤
      ((avoids (layer j H) F).card:ℝ)

/-- All deletions, including those made after viewing the host. The fraction lost
to the approximation is exponentially small in the clique size. -/
theorem moon_moser (hg : 1 < γ) (hg' : γ < 2) :
    ∃ δ c, 0 < δ ∧ 0 < c ∧ WHP 2 fun n H => ∀ j : ℕ, scale 2 n ≤ j →
      (j:ℝ) ≤ γ*scale 2 n → Moon j δ c H := by
  obtain ⟨c,η,hc,hc',hη,hη',hm⟩ := all_marks hg hg'
  obtain ⟨θ,hθ,hθ',hb⟩ := small_bill hc hc' hη
  obtain ⟨ρ,hρ,ht⟩ := truncation_scale (by decide : 0 < 4) hθ
  obtain ⟨_,a,_,_,_,ha,ha',ha₁,_⟩ := rate_parameters ρ hc zero_lt_one
  obtain ⟨z,hz,ht'⟩ := finer_scale hθ ha
  obtain ⟨_,b,_,_,_,hb₀,hb',hb₁,_⟩ := rate_parameters z hc zero_lt_one
  refine ⟨b*a/4,c/2,by positivity,half_pos hc,?_⟩
  apply hm.mono
  filter_upwards [ht,ht',edge_decay hc,
    (scale_top (le_refl 2)).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with n hT hZ hL hr hn H hH j hj hj'
  have hr' : 0 < scale 2 n := by linarith
  have hj₂ := hj'.trans (mul_le_mul_of_nonneg_right hg'.le hr'.le)
  have hj₃ : cutoff 2 η n+1 ≤ j := by
    have h : (cutoff 2 η n:ℝ) ≤ η*scale 2 n := Nat.floor_le (by positivity)
    exact Nat.cast_lt (α:=ℝ) |>.mp (h.trans_lt ((mul_lt_of_lt_one_left hr' hη').trans_le hj))
  have hlow : cutoff 2 θ n ≤ cutoff 2 η n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hθ'.le hr'.le)
  have hlow' : cutoff 2 θ n ≤ j := by omega
  have hbill := hb _ hr'.le _ _ hlow' (Nat.floor_le (by positivity)) hj₂
  obtain ⟨h₁,h₂⟩ := hH j (Nat.le_floor hj') hj₃
  have he : (layer j H).Nonempty := by
    unfold Plentiful at h₁
    apply card_pos.mp
    apply Nat.cast_pos (α:=ℝ) |>.mp
    linarith [ideal_pos hn 2 0 j]
  refine ⟨he,?_⟩
  intro F hf hp
  have hu : 0 < cutoff 2 (2*ρ) n :=
    Nat.cast_pos.mp ((mul_pos hρ hr').trans_le hT.1)
  have ht₀ := hT.2
  have h₀ := edge_finite hn hf (uniform_layer H j) he ha ha' hb₀.le hb'
    (price_pos _ _).le (fun i => (h₂ i).weaken hlow) hlow'
    (by omega) hu (fan_payment hc hρ ha.le ha₁ hT.1)
    (hZ.2.2 j hj) hZ.2.1 (fan_payment hc hz hb₀.le hb₁ hZ.1) (by linarith only [hp])
  rw [curve_full (uniform_layer _ _)] at h₀
  apply (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr he))).mp
  linarith only [h₀,hL _ _ hj₂ hbill]

end
end Typical.Survival
