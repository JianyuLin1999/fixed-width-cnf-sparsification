import IntegerMargin
import WindowConverse

/-!
# Strong converse at the left edge of every integer transition
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}
open Trim Face Escape
variable {δ ξ ε α : ℝ} {M N : ℕ} {W : Dictionary n}
variable {err : ℕ → ℝ} {pieces : ℕ → ℕ}


def Below (m : ℕ) (err : ℕ → ℝ) (C ε c : ℝ) :=
  ∀ M : ℕ → ℕ, (∀ᶠ n in atTop, Buckets.norm m n (M n) ≤ c) →
    ∀ D : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((D n).card:ℝ) ≤ (2:ℝ)^((C-ε)*n.choose 2)) →
      Tendsto (fun n => prob (successes (edges n 2) (D n) (M n) (err n))) atTop (𝓝 0)

theorem integer_converse (hg : 1 < γ) (hg' : γ < 2) (hgb : γ < b)
    (ha : ((m+1:ℕ):ℝ)*Real.log 2 < a) (ha' : a < ((m+1+1:ℕ):ℝ)*Real.log 2)
    (he : 0 < ε) (hc : C ≤ 1) (hd : C-ε/4 < coefficient m a γ)
    (hs : AtMost 2 b err) :
    ∃ c : ℝ, 0 < c ∧ Below m err C ε c := by
  have hk : 2 ≤ 2 := le_rfl
  have hk' : 0 < 2 := by decide
  have ha₀ : 0 < a := lt_trans (mul_pos (by positivity) log2_pos) ha
  obtain ⟨z,hz,hz',hh⟩ := choose_tolerance he
  obtain ⟨β,hb,hb',hsec⟩ := choose_prefix hk' (show 0 < γ by linarith) (by simpa using hg')
  obtain ⟨d,h₀,hd'⟩ := exists_between (max_lt (show 0 < coefficient m a γ from Real.exp_pos _) hd)
  obtain ⟨hd₀,hle⟩ := max_lt_iff.mp h₀
  obtain ⟨x,hx,K,hF⟩ := bounded_anchors hg hg' 0 ha.le ha' hd₀ hd'
  obtain ⟨θ,ht,ht',hesc⟩ := escape_window hk hb hb' hg hg'.le hsec hz
    (show 0 < x/4 by positivity) ha₀
  obtain ⟨ξ,hξ,hξ'⟩ := exists_between (sub_pos.mpr ha)
  obtain ⟨δ,hδ,hr⟩ := Survival.layer_resilience (Nat.succ_pos m) hg hg' hξ
  obtain ⟨c,hc',hM⟩ := affordable hδ K m
  refine ⟨c,hc',?_⟩
  intro M hbound D hD
  have hbal := balanced hk' ⌊1/θ⌋₊ ht
  have htrim := tiny_layer hk hg hgb hs a
  unfold Tiny at htrim
  have hu := Tendsto.add (((hF ⌊1/θ⌋₊).and hesc).and (hbal.and (htrim.and hr)))
    (gap_tendsto hk' he)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => prob_nonneg _
  filter_upwards [hD,hM,hbound,piece_margin _ hξ',sizes hk hg hg'.le hb',eventually_ge_atTop 2,
    (scale_top hk).eventually_ge_atTop 0] with n hD' hm hp hL hj hn hscale
  let L := region (n:=n) (k:=2) (tint z) θ
  let j := sizeAt 2 γ n
  let T := threshold 2 a n j
  let p := T/((n.choose 2:ℝ)+1)
  let G := shadow (n:=n) 2 j p
  have hn₀ : 0 < n := by omega
  obtain ⟨hle',hpay⟩ := hm _ hp
  apply fixed_gap hc he hz hz' hh _ L G hD'
  intro H hH hw'
  obtain ⟨A,hA,han,herr⟩ := hw'
  have hdist : (distance (A.biUnion id) (solutions (edges n 2) H):ℝ) ≤ p :=
    herr.trans hH.2.2.1
  have ht₀ : 0 ≤ T := (Links.fee_pos 0 γ a hn₀).le
  have hclean := (trim_cover (div_nonneg ht₀ (by positivity)) hdist j).1
  have haway (D) (hD : D ⊆ H) : ((away D (L D) j x).card:ℝ) ≤ T := by
    have ho := hH.1.2 D hD _ hj.2.1 hj.2.2.1
    rw [show 4*(x/4) = x by ring] at ho
    exact ho
  by_contra! hno
  apply no_cover ht₀ hj.1 han hdist L haway _ hH.2.2.2 hpay hscale (hL _ hle' _)
  intro W hw
  have hs' : G W ⊆ H := hclean W hw
  have hsmall : ((L (G W)).card:ℝ) ≤ d/4^0*n.choose 2 := by
    rw [pow_zero,div_one]
    apply le_of_not_gt
    intro hgt
    apply hno W (hA hw)
    exact ⟨hs',Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right hle.le (Nat.cast_nonneg _)).trans hgt.le),
      accurate hn ht ht' hH.2.1 hs'⟩
  have h0 : (∅:Point n) ∈ layer 0 H := by
    rw [← grows_empty hk',grows_zero]
    simp
  exact hH.1.1 _ h0 _ (region_small _ hn (tint_pos _).le ht) hsmall

end
end Typical.Links
