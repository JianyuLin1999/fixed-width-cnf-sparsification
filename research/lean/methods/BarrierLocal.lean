import BarrierDebt

/-!
# A disjoint component retains its unpaid differences
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem keeps_live (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (hy : Y ⊆ D) (hf : F ∈ live H X) : F ∈ live (H ∪ G) (X ∪ Y) ∧ F ⊆ W := by
  obtain ⟨hf,hm⟩ := mem_filter.mp hf
  obtain ⟨hf,hn⟩ := mem_filter.mp hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  have h₀ : E \ X ⊆ W := sdiff_subset.trans (hh _ he)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨E,mem_union_left _ he,?_⟩,hn⟩,?_⟩,h₀⟩
  · rw [sdiff_union_distrib,(hd.mono (hh _ he) hy).sdiff_eq_left,inter_eq_left.mpr sdiff_subset]
  intro T ht he'
  obtain ⟨ht,hl⟩ := mem_filter.mp ht
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
  rcases mem_union.mp hu with hu|hu
  · exact hm _ (mem_filter.mpr ⟨mem_image.mpr ⟨U,hu,by
      rw [sdiff_union_distrib,(hd.mono (hh _ hu) hy).sdiff_eq_left,inter_eq_left.mpr sdiff_subset]⟩,hl⟩) he'
  · obtain ⟨v,hv⟩ := hl
    exact False.elim (disjoint_left.mp hd (h₀ (he' hv)) (hg _ hu (mem_sdiff.mp hv).1))

theorem keeps_remain (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (hx : X ⊆ W) (hy : Y ⊆ D) (ht : 0 ≤ t) (hp : 0 ≤ p) (s : ℕ) :
    remain H (low H W X t p s) X ⊆
      remain (H ∪ G) (low (H ∪ G) (W ∪ D) (X ∪ Y) t p s) (X ∪ Y) := by
  intro F hf
  obtain ⟨hf,hl⟩ := mem_filter.mp hf
  obtain ⟨ha,hb⟩ := keeps_live hd hh hg hy hf
  refine mem_filter.mpr ⟨ha,?_⟩
  intro E he he'
  have hw := he'.trans hb
  obtain ⟨_,hn,hs,⟨T,hT,hT'⟩,hc⟩ := mem_filter.mp he
  have hT₁ : T ∈ H := by
    rcases mem_union.mp hT with h|h
    · exact h
    obtain ⟨v,hv⟩ := hn
    exact False.elim (disjoint_left.mp hd (hw hv) (hg _ h (hT' hv)))
  refine hl E (mem_filter.mpr ⟨mem_powerset.mpr hw,hn,hs,⟨T,hT₁,hT'⟩,?_⟩) he'
  rw [union_right_comm X Y E,product_score hd hh hg (union_subset hx hw) hy ht hp,
    product_score hd hh hg hx hy ht hp,←mul_assoc] at hc
  exact lt_of_mul_lt_mul_right hc (val_nn ht (by positivity) ..)

end
end Flagship.Containers.Routing.RatioBound.Barrier
