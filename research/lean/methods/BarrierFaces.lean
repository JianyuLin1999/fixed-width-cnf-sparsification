import RatioTail

/-!
# Numbers of nested pairs of faces
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem upper_count (hx : X ⊆ W) (hi : X.card = i) (hj : i ≤ j) :
    ((W.powersetCard j).filter fun Y => X ⊆ Y).card =
      (W.card-i).choose (j-i) := by
  rw [←hi,←card_sdiff_of_subset hx,←card_powersetCard]
  apply card_bij' (fun Y _ => Y \ X) (fun S _ => S ∪ X)
  · intro Y hy
    obtain ⟨h1,hl⟩ := mem_filter.mp hy
    obtain ⟨h2,h3⟩ := mem_powersetCard.mp h1
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff h2 Subset.rfl,by rw [card_sdiff_of_subset hl,h3]⟩
  · intro S hs
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
    have hd : Disjoint S X := disjoint_left.mpr fun _ hz ht => (mem_sdiff.mp (hs hz)).2 ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hs.trans sdiff_subset) hx,
      by rw [card_union_of_disjoint hd,hc];omega⟩,subset_union_right⟩
  · intro Y hy
    exact sdiff_union_of_subset (mem_filter.mp hy).2
  · intro S hs
    ext v
    have h : v ∈ S → v ∉ X :=
      fun hv => (mem_sdiff.mp ((mem_powersetCard.mp hs).1 hv)).2
    simp only [mem_sdiff,mem_union];tauto

theorem lower_count (hy : Y ⊆ W) (hj : Y.card = j) (i : ℕ) :
    ((W.powersetCard i).filter fun X => X ⊆ Y).card = j.choose i := by
  have h : ((W.powersetCard i).filter fun X => X ⊆ Y) = Y.powersetCard i := by
    ext X
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun ⟨h,h'⟩ => ⟨h',h.2⟩,fun ⟨h,h'⟩ => ⟨⟨h.trans hy,h'⟩,h⟩⟩
  rw [h,card_powersetCard,hj]

end
end Flagship.Containers.Routing.RatioBound.Barrier
