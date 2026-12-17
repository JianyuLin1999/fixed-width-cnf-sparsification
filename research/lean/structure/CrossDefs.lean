import ChainFree
import PivotalDifferential

/-!
# Sparse crossing traces on individual edges
-/
namespace Flagship.Containers.Routing.Cross
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y Z S E F U T : Finset V} {v : V}
variable {q p x y t a b δ : ℝ} {m k n r i h l d : ℕ}


/-- A subset of one of two incomparable traces of size at least two. -/
def Clash (H : Graph V) (S : Finset V) : Prop :=
  1 < S.card ∧ ∃ E ∈ H, ∃ F ∈ H, ∃ G ∈ H, S ⊆ E ∩ F ∧ 1 < (E ∩ G).card ∧
    ¬ (E ∩ F ⊆ E ∩ G ∨ E ∩ G ⊆ E ∩ F)

/-- Every crossing set inside a fixed edge has an anchor with a short list
of potential companions. The lists may depend on the edge. -/
def Sparse (H : Graph V) (d : ℕ) : Prop :=
  ∀ C ∈ H, ∃ L : V → Finset V, (∀ v, (L v).card ≤ d) ∧
    ∀ S, S ⊆ C → Clash H S → ∃ v ∈ S, S.erase v ⊆ L v

def Depth (H : Graph V) (m : ℕ) : Prop :=
  ∀ S, Clash H S → S.card ≤ m + 1

theorem Sparse.depth (hs : Sparse H d) : Depth H d := by
  intro S h
  obtain ⟨_,E,he,F,_,G,_,hsub,_,_⟩ := id h
  obtain ⟨L,hm,hL⟩ := hs E he
  obtain ⟨v,hv,hv'⟩ := hL S (hsub.trans inter_subset_left) h
  have ht := (card_le_card hv').trans (hm v)
  rw [card_erase_of_mem hv] at ht
  omega

theorem base (hd : Depth H 0) : ChainOnEdges H := by
  intro E he F hf G hg hf' hg'
  by_contra h
  exact (not_lt.mpr (hd (E ∩ F) ⟨hf',E,he,F,hf,G,hg,Subset.rfl,hg',h⟩)) hf'

theorem Clash.larger (h : Clash A S) (hh : A ⊆ H) : Clash H S := by
  obtain ⟨hs,E,he,F,hf,G,hg,h⟩ := h
  exact ⟨hs,E,hh he,F,hh hf,G,hh hg,h⟩

theorem Sparse.smaller (hs : Sparse H d) (hh : A ⊆ H) : Sparse A d := by
  intro C hc
  obtain ⟨L,hm,hL⟩ := hs C (hh hc)
  exact ⟨L,hm,fun S h h' => hL S h (h'.larger hh)⟩

theorem Depth.smaller (hd : Depth H m) (hh : A ⊆ H) : Depth A m :=
  fun S h => hd S (h.larger hh)

def dropAll (H : Graph V) (X : Finset V) := H.image (fun E => E \ X)

theorem order_drop (hs : E ∩ F ⊆ E ∩ U) (X : Finset V) :
    (E \ X) ∩ (F \ X) ⊆ (E \ X) ∩ (U \ X) := by
  intro v hv
  obtain ⟨he,hf⟩ := mem_inter.mp hv
  have hu := (mem_inter.mp (hs (mem_inter.mpr
    ⟨(mem_sdiff.mp he).1,(mem_sdiff.mp hf).1⟩))).2
  exact mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨hu,(mem_sdiff.mp he).2⟩⟩

theorem Clash.lift (h : Clash (dropAll H X) S) (hT : S ⊆ T)
    (hx : ∀ E ∈ H, T ⊆ S ∪ E) : Clash H T := by
  obtain ⟨hs,E,he',F,hf',G,hg',h1,h2,h3⟩ := h
  obtain ⟨E,he,rfl⟩ := mem_image.mp he'
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hf'
  obtain ⟨G,hg,rfl⟩ := mem_image.mp hg'
  refine ⟨hs.trans_le (card_le_card hT),E,he,F,hf,G,hg,?_,?_,?_⟩
  · have h0 : S ⊆ E ∩ F := h1.trans (inter_subset_inter sdiff_subset sdiff_subset)
    exact subset_inter ((hx E he).trans (union_subset (h0.trans inter_subset_left) Subset.rfl))
      ((hx F hf).trans (union_subset (h0.trans inter_subset_right) Subset.rfl))
  · exact h2.trans_le (card_le_card (inter_subset_inter sdiff_subset sdiff_subset))
  · exact fun h => h3 (h.imp (fun u => order_drop u X) (fun u => order_drop u X))

theorem Sparse.drop (hs : Sparse H d) (X : Finset V) : Sparse (dropAll H X) d := by
  intro C hc'
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hc'
  obtain ⟨L,hm,hL⟩ := hs C hc
  exact ⟨L,hm,fun S h h' => hL S (h.trans sdiff_subset)
    (h'.lift Subset.rfl fun _ _ => subset_union_left)⟩

theorem Sparse.rest (hs : Sparse H d) (S W : Finset V) : Sparse (residual H S W) d :=
  (hs.smaller (show induced H (S ∪ W) ⊆ H from filter_subset _ _)).drop S

theorem stars (H : Graph V) (v : V) : spokes H v = dropAll H {v} := by
  simp only [spokes,dropAll,sdiff_singleton_eq_erase]

theorem Depth.step (hd : Depth H (m+1)) (hv : ∀ E ∈ H, v ∈ E) :
    Depth (spokes H v) m := by
  rw [stars]
  intro S h
  have nh : v ∉ S := by
    obtain ⟨_,E,he,F,_,G,_,h1,_,_⟩ := h
    obtain ⟨E,he,rfl⟩ := mem_image.mp he
    exact fun h => (mem_sdiff.mp (mem_inter.mp (h1 h)).1).2 (mem_singleton_self _)
  have h' := hd (insert v S) (h.lift (subset_insert ..) fun E he =>
    insert_subset (mem_union_right _ (hv E he)) subset_union_left)
  rw [card_insert_of_notMem nh] at h'
  omega

end
end Flagship.Containers.Routing.Cross
