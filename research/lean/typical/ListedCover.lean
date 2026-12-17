import RegionCost

/-!
# Turning an approximate dictionary representation into a list of regions

The same decoding function is used for every piece. Regions appearing
multiple times may be discarded down to one copy.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face Escape Trim
open scoped Classical Topology
noncomputable section
variable {n j s : ℕ} {H D R : Graph n 2} {T u d t γ : ℝ}
variable {A : Dictionary n} {G : Finset (Point n) → Graph n 2}

theorem allowed (hd : D ⊆ H) (hj : 2 ≤ j) :
    layer j D ⊆ away D R j u ∪ part H R j u := by
  intro Y hy
  by_cases h : Escape.inside R Y ≤ 1-u
  · exact mem_union_left _ (mem_away.mpr ⟨hy,h⟩)
  apply mem_union_right
  apply mem_filter.mpr
  rw [grows_empty (by decide : 0 < 2)]
  have he := inside_total R (show 2 ≤ Y.card by rw [(mem_filter.mp hy).2]; exact hj)
  exact ⟨layer_mono hd _ hy,by linarith⟩

theorem reduce_loss (hj : 2 ≤ j) (hC : ∀ W ∈ A, G W ⊆ H)
    (L : Graph n 2 → Graph n 2)
    (he : ∀ W ∈ A, ((away (G W) (L (G W)) j u).card:ℝ) ≤ T) :
    ((layer j H \ (A.image (fun W => L (G W))).biUnion (fun R => part H R j u)).card:ℝ) ≤
      ((layer j H \ A.biUnion (fun W => layer j (G W))).card:ℝ) + A.card*T := by
  let I := A.image (fun W => L (G W))
  let B := fun W => away (G W) (L (G W)) j u
  have hs : layer j H \ I.biUnion (fun R => part H R j u) ⊆
      (layer j H \ A.biUnion (fun W => layer j (G W))) ∪ A.biUnion B := by
    intro Y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    by_cases h : Y ∈ A.biUnion (fun W => layer j (G W))
    · obtain ⟨W,hw,hm⟩ := mem_biUnion.mp h
      have hu := mem_union.mp (allowed (R:=L (G W)) (u:=u) (hC W hw) hj hm)
      exact mem_union_right _ (mem_biUnion.mpr ⟨W,hw,hu.resolve_right
        (fun h => hn (mem_biUnion.mpr ⟨_,mem_image_of_mem _ hw,h⟩))⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
  apply (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))).trans
  rw [Nat.cast_add,Nat.cast_sum]
  refine add_le_add le_rfl ((sum_le_sum he).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

def toll (γ : ℝ) (n : ℕ) := fee 0 γ (2*Real.log 2) n/((n.choose 2:ℝ)+1)
def decoder (γ : ℝ) (n : ℕ) := shadow (n:=n) 2 (sizeAt 2 γ n) (toll γ n)

theorem listed (hn : 0 < n) (hj : 2 ≤ sizeAt 2 γ n) (hc : A.card ≤ n)
    (h : (distance (A.biUnion id) (solutions (edges n 2) H):ℝ) ≤ toll γ n)
    (L : Graph n 2 → Graph n 2)
    (he : ∀ D ⊆ H, ((away D (L D) (sizeAt 2 γ n) u).card:ℝ) ≤ fee 0 γ (2*Real.log 2) n)
    (hs : ∀ W ∈ A, L (decoder γ n W) ∈ regions n 2 s ∧
      ((L (decoder γ n W)).card:ℝ) ≤ d*n.choose 2) :
    Listed H (A.image (fun W => L (decoder γ n W))) s (sizeAt 2 γ n) u d (leak γ n) := by
  let T := fee 0 γ (2*Real.log 2) n
  have ht : 0 ≤ T := (fee_pos _ _ _ hn).le
  have ht' : 0 ≤ toll γ n := div_nonneg ht (by positivity)
  obtain ⟨hC,hl⟩ := trim_cover ht' h (sizeAt 2 γ n)
  refine ⟨card_image_le.trans hc,?_,?_⟩
  · intro R hr
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hr
    exact hs W hw
  apply (reduce_loss (G:=decoder γ n) hj hC L (fun W hw => he _ (hC W hw))).trans
  have hf : toll γ n ≤ T := div_le_self ht (by simp)
  have hp : (n.choose 2:ℝ)*toll γ n ≤ T := by
    have hu : ((n.choose 2:ℝ)+1)*toll γ n = T := mul_div_cancel₀ _ (by positivity)
    linarith
  have ha := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg A.card)
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ht
  change _ ≤ (1+2*(n:ℝ))*T
  apply (add_le_add hl le_rfl).trans
  linarith only [hf,ha,hb]

end
end Typical.FirstWindow
