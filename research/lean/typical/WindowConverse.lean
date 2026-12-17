import ListedCover

/-!
# The two-round argument gives a strong converse for arbitrary dictionaries
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face Escape Trim
open scoped Classical Topology
noncomputable section
variable {x y d b γ ε C : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

theorem converse (hg : 1 < γ) (hg' : γ < 2) (hgb : γ < b)
    (he : 0 < ε) (hc : C ≤ 1) (hd : C-ε/4 ≤ d)
    (h : Feasible γ d x y) (hs : AtMost 2 b err)
    (hM : ∀ᶠ n : ℕ in atTop, (M n:ℝ) < need x y*n)
    (D : ∀ n, Dictionary n)
    (hD : ∀ᶠ n : ℕ in atTop, ((D n).card:ℝ) ≤ (2:ℝ)^((C-ε)*n.choose 2)) :
    Tendsto (fun n => prob (successes (edges n 2) (D n) (M n) (err n))) atTop (𝓝 0) := by
  have hk : 2 ≤ 2 := le_rfl
  have hk' : 0 < 2 := by decide
  obtain ⟨z,hz,hz',hh⟩ := choose_tolerance he
  obtain ⟨β,hb,hb',hsec⟩ := choose_prefix hk' (show 0 < γ by linarith) (by simpa using hg')
  obtain ⟨w,hw,hW⟩ := obstruction hg hg' h
  obtain ⟨θ,ht,ht',hesc⟩ := escape_window hk hb hb' hg hg'.le hsec hz
    (show 0 < w/4 by positivity) (mul_pos (by norm_num : (0:ℝ)<2) log2_pos)
  have hobs := hW w le_rfl ⌊1/θ⌋₊
  have hbal := balanced hk' ⌊1/θ⌋₊ ht
  have htrim := tiny_layer hk hg hgb hs (2*Real.log 2)
  unfold Tiny at htrim
  have hu := Tendsto.add ((hobs.and hesc).and (hbal.and htrim)) (gap_tendsto hk' he)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  filter_upwards [hD,hM,sizes hk hg hg'.le hb',eventually_ge_atTop 2] with n hD' hm hj hn
  let L := region (n:=n) (k:=2) (tint z) θ
  have hn₀ : 0 < n := by omega
  apply fixed_gap hc he hz hz' hh _ L (decoder γ n) hD'
  intro H hH hw'
  obtain ⟨A,hA,ha,herr⟩ := hw'
  have hsize : (A.card:ℝ) < need x y*n := (Nat.cast_le.mpr ha).trans_lt hm
  have ha' : A.card ≤ n := by
    have hle : need x y ≤ 1 := by unfold need; linarith [h.fraction,h.order]
    exact Nat.cast_le.mp (hsize.le.trans (mul_le_of_le_one_left (by positivity) hle))
  have hdist : (distance (A.biUnion id) (solutions (edges n 2) H):ℝ) ≤ toll γ n :=
    herr.trans hH.2.2
  have ht₀ : 0 ≤ toll γ n := div_nonneg (Links.fee_pos _ _ _ hn₀).le (by positivity)
  have hclean := (trim_cover ht₀ hdist (sizeAt 2 γ n)).1
  have haway (G) (hG : G ⊆ H) :
      ((away G (L G) (sizeAt 2 γ n) w).card:ℝ) ≤ Links.fee 0 γ (2*Real.log 2) n := by
    have ho := hH.1.2 G hG _ hj.2.1 hj.2.2.1
    rw [show 4*(w/4) = w by ring] at ho
    exact ho
  by_contra! hno
  have hsmall (W) (hw : W ∈ A) : L (decoder γ n W) ∈ regions n 2 ⌊1/θ⌋₊ ∧
      ((L (decoder γ n W)).card:ℝ) ≤ d*n.choose 2 := by
    have hs' : decoder γ n W ⊆ H := hclean W hw
    refine ⟨region_small _ hn (tint_pos _).le ht,le_of_not_gt ?_⟩
    intro hgt
    apply hno W (hA hw)
    exact ⟨hs',Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans hgt.le),
      accurate hn ht ht' hH.2.1 hs'⟩
  have hl := listed hn₀ hj.1 ha' hdist L haway hsmall
  exact hsize.not_ge ((hH.1.1 _ hl).trans (Nat.cast_le.mpr card_image_le))

end
end Typical.FirstWindow
