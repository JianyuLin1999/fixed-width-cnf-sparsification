import Charge

/-!
# Decoding a graph beyond the first integer transition
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments Face Escape
open scoped Classical Topology
noncomputable section
variable {n j m : ℕ} {H D R : Graph n 2} {x d a b γ ε z : ℝ}

theorem graph_sum (hd : D ⊆ H) (hj : 2 ≤ j) :
    ((layer j D).card:ℝ) ≤ ((away D R j x).card:ℝ) + (family H ∅ R j x).card := by
  have hs : layer j D ⊆ away D R j x ∪ family H ∅ R j x := by
    intro Y hy
    by_cases h : inside R Y ≤ 1-x
    · exact mem_union_left _ (mem_away.mpr ⟨hy,h⟩)
    apply mem_union_right
    apply mem_filter.mpr
    rw [grows_empty (by decide : 0 < 2)]
    have he := inside_total R (show 2 ≤ Y.card by rw [(mem_filter.mp hy).2]; exact hj)
    exact ⟨layer_mono hd _ hy,by linarith⟩
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem read (hg : 1 < γ) (hg' : γ < 2) (hz : 0 < z)
    (ha : 0 < a) (ha' : a < ((m+1:ℕ):ℝ)*Real.log 2)
    (hd : d-ε/4 < coefficient m a γ) :
    ReadsLayer 2 γ a d ε z := by
  have hk : 2 ≤ 2 := le_rfl
  have hk' : 0 < 2 := by decide
  have hg₀ : 0 < γ := by linarith
  obtain ⟨β,hb,hb',hsec⟩ := choose_prefix hk' hg₀ (by simpa using hg')
  obtain ⟨d',hd₀,hd₁⟩ := exists_between (max_lt
    (show 0 < coefficient m a γ from Real.exp_pos _) hd)
  obtain ⟨x,hx,hF⟩ := link_bound hg hg' 0 ha' (max_lt_iff.mp hd₀).1 hd₁
  obtain ⟨θ,ht,ht',he⟩ := escape_window hk hb hb' hg hg'.le hsec hz
    (show 0 < x/4 by positivity) ha
  have hh := balanced hk' ⌊1/θ⌋₊ ht
  refine ⟨fun _ => region (tint z) θ,?_⟩
  apply WHP.mono ((he.and (hF ⌊1/θ⌋₊)).and hh)
  filter_upwards [sizes hk hg hg'.le hb',eventually_ge_atTop 2] with n hs hn H hH D hD hbig
  refine ⟨hD,Nat.ceil_le.mpr ?_,accurate hn ht ht' hH.2 hD⟩
  by_contra! hsmall
  let R := region (tint z) θ D
  have hc : (R.card:ℝ) ≤ d'/4^0*n.choose 2 := by
    rw [pow_zero,div_one]
    exact hsmall.le.trans (mul_le_mul_of_nonneg_right (max_lt_iff.mp hd₀).2.le
      (Nat.cast_nonneg (n.choose 2) (α:=ℝ)))
  have h0 : (∅:Point n) ∈ layer 0 H := by
    rw [← grows_empty hk',grows_zero]
    simp
  have hbound := hH.1.2 _ h0 R (region_small D hn (tint_pos _).le ht) hc
  simp only [fee,length,Nat.sub_zero] at hbound
  have haway := hH.1.1 D hD _ hs.2.1 hs.2.2.1
  rw [show 4*(x/4) = x by ring] at haway
  have hsum := (graph_sum (R:=R) (x:=x) hD hs.1).trans (add_le_add haway hbound)
  have hp := mul_pos (price_pos a (scale 2 n))
    (ideal_pos (by omega : 0 < n) 2 0 (sizeAt 2 γ n))
  unfold threshold at hbig
  linarith only [hsum,hbig,hp]

end
end Typical.Links
