import Spend

/-!
# Forcing one more vertex despite a bounded forbidden list
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n j s K : ℕ} {H R : Graph n 2} {U : Point n} {x y z d a b c γ : ℝ}
variable {I J : Finset (Graph n 2)}

def Forcing (s K : ℕ) (γ c d z x : ℝ) (n : ℕ) (H : Graph n 2) : Prop :=
  ∀ I, Listed H I s (sizeAt 2 γ n) x d (leak γ n) →
    ∀ U : Point n, c*n ≤ (U.card:ℝ) →
    ∀ J : Finset (Graph n 2), J.card ≤ K →
    ∃ R ∈ I, R ∉ J ∧ ∃ v ∈ U, z/4*n.choose 2 < ((portion H R U v).card:ℝ)

theorem forcing (K : ℕ) (hg : 1 < γ) (hg' : γ < 2) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : Real.log 2 + -γ*Real.log c < a)
    (hb : a-Real.log 2 < b) (hb' : b < Real.log 2)
    (hd : 0 < d) (hd' : d < coefficient 0 a γ)
    (hz : d < z) (hz' : z < coefficient 0 b γ) :
    ∃ w : ℝ, 0 < w ∧ ∀ x, x ≤ w → ∀ s : ℕ, WHP 2 (Forcing s K γ c d z x) := by
  have ha' : 0 < a := by
    have hl := mul_nonneg_of_nonpos_of_nonpos (show -γ ≤ 0 by linarith) (Real.log_nonpos hc.le hc')
    linarith [log2_pos]
  have hb₀ : b < ((0+1:ℕ):ℝ)*Real.log 2 := by simpa
  obtain ⟨y,hy,hY⟩ := no_anchor hg hg' ha' hb hb' hd hd' hz hz'
  obtain ⟨u,hu,hU⟩ := link_bound hg hg' 0 hb₀ hd (hz.trans hz')
  refine ⟨min y u,lt_min hy hu,?_⟩
  intro x hx s
  obtain ⟨hxy,hxu⟩ := le_min_iff.mp hx
  apply WHP.mono (((hY s).and (hU s)).and (Dense.simultaneous hc hg hg'))
  filter_upwards [affordable γ K ha hb hb',eventually_gt_atTop (0:ℕ)] with n ht hn H hH I hI U hUc J hJ
  refine force (J:=J) (U:=U) hI (fee_pos 0 γ a hn).le (fee_pos 0 γ b hn).le ?_ ?_ ?_
  · intro R hr
    obtain ⟨hr,hR⟩ := hI.small R hr
    apply le_trans (Nat.cast_le.mpr (card_le_card (part_mono hxu)))
    exact hH.1.2 _ (empty_layer H) R hr (by simpa using hR)
  · intro R hr h
    obtain ⟨hr,hR⟩ := hI.small R hr
    apply hH.1.1 _ (support_region (le_refl 2) U hr)
      ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hR) _ (part_inside hxy)
    intro Y hy v hv
    exact h v ((Dense.mem_inside.mp (mem_inter.mp hy).1).1 hv)
  have hbig := hH.2 U c le_rfl hc' hUc
  rw [← unit] at hbig
  apply lt_of_le_of_lt _ (ht.trans_le hbig)
  exact add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) (fee_pos _ _ _ hn).le))

end
end Typical.FirstWindow
