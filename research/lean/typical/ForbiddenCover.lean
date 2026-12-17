import BoundedAnchors
import CliqueResilience
import ListedCover

/-!
# From the exceptional anchors of individual regions to a common forbidden list
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}
open Trim Face Escape
variable {δ ξ ε α : ℝ} {M N : ℕ} {W : Dictionary n}


def budget (a : ℝ) (j n : ℕ) := threshold 2 a n j/((n.choose 2:ℝ)+1)

theorem merged_cost {I : Finset (Graph n 2)} (A : Finset (Point n))
    (U : Graph n 2 → Finset (Point n))
    (hs : ∀ R ∈ I, Listed h K T (U R)) :
    ∃ F, Survival.Uniform F h ∧ F.card ≤ I.card*K ∧
      ((Survival.avoids A F).card:ℝ) ≤ ((A \ I.biUnion U).card:ℝ)+I.card*T := by
  obtain ⟨F,hf,hk,hF⟩ := merge_lists I U hs
  let V := fun R => Survival.avoids (U R) F
  have hu : Survival.avoids A F ⊆ (A \ I.biUnion U) ∪ I.biUnion V := by
    intro Y hy
    obtain ⟨hY,hf⟩ := mem_filter.mp hy
    by_cases h : Y ∈ I.biUnion U
    · obtain ⟨R,hr,hy⟩ := mem_biUnion.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨R,hr,mem_filter.mpr ⟨hy,hf⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hY,h⟩)
  have hc := (card_le_card hu).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  refine ⟨F,hf,hk,(Nat.cast_le.mpr hc).trans ?_⟩
  rw [Nat.cast_add,Nat.cast_sum]
  apply add_le_add le_rfl
  exact (sum_le_sum hF).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem no_cover (ht : 0 ≤ T) (hj : 2 ≤ j)
    (hn : W.card ≤ M) (hdis : (distance (W.biUnion id) (solutions (edges n 2) H):ℝ) ≤
       T/((n.choose 2:ℝ)+1)) (L : Graph n 2 → Graph n 2)
    (he : ∀ G ⊆ H, ((away G (L G) j u).card:ℝ) ≤ T)
    (hs : ∀ V ∈ W, Listed h K T (FirstWindow.part H
      (L (shadow 2 j (T/((n.choose 2:ℝ)+1)) V)) j u))
    (hr : Survival.Resilient h j ξ δ H)
    (hp : (M:ℝ)*K*scale 2 n^(h-1) ≤ δ*(n:ℝ)^h)
    (h₀ : 0 ≤ scale 2 n) (hL : (1+3*(M:ℝ))*T < price ξ (scale 2 n)*ideal n 2 0 j) : False := by
  let p := T/((n.choose 2:ℝ)+1)
  let G := shadow (n:=n) 2 j p
  let I := W.image (fun V => L (G V))
  have hI : I.card ≤ W.card := card_image_le
  have hP : 0 ≤ p := div_nonneg ht (by positivity)
  obtain ⟨hclean,herr⟩ := trim_cover hP hdis j
  have hpay := FirstWindow.reduce_loss (G:=G) hj hclean L
    (fun V hv => he _ (hclean V hv))
  have hh (R) (hr : R ∈ I) : Listed h K T (FirstWindow.part H R j u) := by
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hr
    exact hs _ hv
  obtain ⟨F,hf,hk,hc⟩ := merged_cost (layer j H) _ hh
  have hF : (F.card:ℝ)*scale 2 n^(h-1) ≤ δ*(n:ℝ)^h := by
    apply le_trans _ hp
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (hk.trans (Nat.mul_le_mul_right _ (hI.trans hn)))) (pow_nonneg h₀ _)
  apply hL.not_ge
  apply (hr F hf hF).trans
  apply hc.trans
  apply le_trans (add_le_add (hpay.trans (add_le_add_left herr _)) le_rfl)
  have he' : ((n.choose 2:ℝ)+1)*p = T := mul_div_cancel₀ _ (by positivity)
  have h₁ : p ≤ T := div_le_self ht (by simp)
  have h₂ := mul_le_mul_of_nonneg_left (show (n.choose 2:ℝ)*p ≤ T by linarith)
    (Nat.cast_nonneg W.card)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht
  have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hI.trans hn)) ht
  change p+W.card*((n.choose 2:ℝ)*p)+W.card*T+I.card*T ≤ _
  linarith only [h₁,h₂,h₃,h₄]

end
end Typical.Links
