import PositiveRules

/-!
# The starred union satisfies every rule triggered by a clean support
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
variable {K : Type} [Fintype K] [DecidableEq K] [DecidableEq I] {R T : Finset V}
  {A G s : Finset I} {f : I → Finset V} {F : (I → Finset K) → Finset V}
  {S W : Finset (Finset V)} {U : Finset V} {u w : I → Finset K} {B : Finset (I → Finset K)}

omit [DecidableEq K] in
theorem Display.star_contains (h : Display R T A f F) (hs : s ⊆ A)
    (hu : Fits s u w) : F w ⊆ F (stars u s univ) := by
  intro v hv
  by_contra hn
  obtain ⟨i,hi,hv',he⟩ := h.changes _ _ v hv hn
  have ht : i ∈ s := by
    by_contra hx
    exact he (by simp [stars,hx,hu i hx])
  obtain ⟨q,hq,h'⟩ := h.letters i (hs ht)
  rw [← hq] at hv'
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv'
  exact hn ((h' _ _).mpr (by simp [stars,ht]))

omit [DecidableEq I] in
theorem Display.missing (h : Display R T A f F) {i : I} (hi : i ∈ A)
    (hu : ¬ f i ⊆ U ∩ R) :
    ∃ l ∈ maximalProper K, ∀ w, w i = l → U ∩ f i ⊆ F w := by
  obtain ⟨q,hq,h'⟩ := h.letters i hi
  obtain ⟨v,hv,hn⟩ := not_subset.mp hu
  have hv' : v ∉ U := fun he => hn (mem_inter.mpr ⟨he,h.marked _ hi hv⟩)
  rw [← hq] at hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  refine ⟨univ.erase a,mem_image_of_mem _ (mem_univ _),?_⟩
  intro w hw v hv
  obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
  rw [← hq] at hv₂
  obtain ⟨b,_,rfl⟩ := mem_image.mp hv₂
  have hne : b ≠ a := fun he => hv' (he ▸ hv₁)
  exact (h' w b).mpr (by simp [hw,hne])

theorem Display.star (h : Display R T A f F) (hW : Controlled S W)
    (hb : ∀ w ∈ B, F w ∈ W) (hc : Clean (footprint R S) T f d G)
    (hg : G ⊆ A) (hs : s ⊆ G) (hu : Shatters B (maximalProper K) d s u) :
    F (stars u s univ) ∈ W := by
  apply hW
  intro U hh hz
  have ht : U ∩ R ⊆ T := (inter_subset_inter_right hz).trans (h.on_points _)
  obtain ⟨hcard,hm⟩ := hc (U ∩ R) (mem_image_of_mem _ hh) ht
  let J := s ∩ touch G f (U ∩ R)
  have hj : J ⊆ s := inter_subset_left
  have hj' : J ⊆ G := hj.trans hs
  have hjc : J.card ≤ d := (card_le_card inter_subset_right).trans hcard
  choose a ha he using fun i : ↥J =>
    h.missing (hg (hj' i.property)) (hm i.val (hj' i.property))
  obtain ⟨w,hw,hf⟩ := hu J hj hjc a ha
  obtain ⟨hf,hp⟩ := (fits_child hj u w a).mp hf
  refine ⟨F w,hb _ hw,?_,h.star_contains (hs.trans hg) hf⟩
  intro v hv
  by_contra hn
  obtain ⟨i,hi,hv',hne⟩ := h.changes _ _ v (hz hv) hn
  have hi' : i ∈ s := by
    by_contra hx
    exact hne (by simp [stars,hx,hf i hx])
  have hj₀ : i ∈ J := mem_inter.mpr ⟨hi',mem_filter.mpr ⟨hs hi',not_disjoint_iff.mpr
    ⟨v,hv',mem_inter.mpr ⟨hv,h.marked i hi hv'⟩⟩⟩⟩
  exact hn (he ⟨i,hj₀⟩ w (congrFun hp _) (mem_inter.mpr ⟨hv,hv'⟩))

end
end Robust.Explicit
