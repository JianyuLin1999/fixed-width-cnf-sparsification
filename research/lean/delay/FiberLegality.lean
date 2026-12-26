import FiberSpace

/-!
# Independence on the last copy conditional on the shared coordinates
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable {D : Finset (V × ℕ)}

def readB (B : Finset V) (D : Finset (V × ℕ)) := B.filter fun i => band 0 i ∈ D

theorem read_mono {D D' : Finset (V × ℕ)} (hs : D ⊆ D') (B : Finset V) :
    readB B D ⊆ readB B D' := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hs (mem_filter.mp hi).2⟩

theorem read_page (hd : Disjoint B A) (hy : Y ⊆ B) (hs : D ⊆ page A m) :
    readB B (Y.image (band 0) ∪ D) = Y := by
  ext i
  simp only [readB,mem_filter,mem_union,mem_image]
  constructor
  · rintro ⟨hi,h | h⟩
    · obtain ⟨v,hv,he⟩ := h
      exact (show v = i from (band 0).injective he) ▸ hv
    exact (disjoint_left.mp hd hi (mem_product.mp (hs h)).1).elim
  exact fun h => ⟨hy h,Or.inl ⟨i,h,rfl⟩⟩

theorem pile_succ (hd : Disjoint B A) (hx : X ⊆ A) (hy : Y ⊆ B) (hs : D ⊆ page A m)
    (H : Graph V) :
    Legal (pile A (m+1) H) (Y.image (band 0) ∪ (X.image (band m) ∪ D)) ↔
      Legal H (X ∪ Y) ∧ Legal (pile A m H) (Y.image (band 0) ∪ D) := by
  have hy' {i} (hi : i ∈ Y) : i ∉ A := disjoint_left.mp hd (hy hi)
  have old {E : Finset V} {j : ℕ} (hj : j < m) (he : E.image (tag A j) ⊆
      Y.image (band 0) ∪ (X.image (band m) ∪ D)) :
      E.image (tag A j) ⊆ Y.image (band 0) ∪ D := by
    intro z hz
    rcases mem_union.mp (he hz) with h|h
    · exact mem_union_left _ h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨v,hv,he⟩ := mem_image.mp h
      have hv' : v = i := congrArg Prod.fst he
      subst v
      have := congrArg Prod.snd he
      simp [tag_val,band_val,hx hv,hj.ne'] at this
    exact mem_union_right _ h
  constructor
  · intro hh
    constructor
    · intro E he hu
      apply hh _ (in_pile.mpr ⟨m,by omega,E,he,rfl⟩)
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rcases mem_union.mp (hu hi) with h|h
      · exact mem_union_right _ (mem_union_left _
          (mem_image.mpr ⟨i,h,by simp [tag_val,band_val,hx h]⟩))
      exact mem_union_left _ (mem_image.mpr ⟨i,h,by simp [tag_val,band_val,hy' h]⟩)
    intro L hl hu
    obtain ⟨j,hj,E,he,rfl⟩ := in_pile.mp hl
    exact hh _ (in_pile.mpr ⟨j,by omega,E,he,rfl⟩)
      (hu.trans (union_subset_union (Subset.refl _) subset_union_right))
  rintro ⟨hh,hg⟩ L hl hu
  obtain ⟨j,hj,E,he,rfl⟩ := in_pile.mp hl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
  · exact hg _ (in_pile.mpr ⟨_,h,_,he,rfl⟩) (old h hu)
  apply hh E he
  intro i hi
  rcases mem_union.mp (hu (mem_image_of_mem _ hi)) with h|h
  · obtain ⟨v,hv,he⟩ := mem_image.mp h
    have hv' : v = i := congrArg Prod.fst he
    exact mem_union_right _ (hv' ▸ hv)
  rcases mem_union.mp h with h|h
  · obtain ⟨v,hv,he⟩ := mem_image.mp h
    have hv' : v = i := congrArg Prod.fst he
    exact mem_union_left _ (hv' ▸ hv)
  obtain ⟨ha,hk⟩ := mem_product.mp (hs h)
  rw [fst_tag] at ha
  simp [tag_val,ha] at hk

end
end Flagship.Containers.Routing.Fibers
