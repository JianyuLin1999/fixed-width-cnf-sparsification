import LocalRule
import ProjectedDictionary

/-!
# Embedding disjoint local grids into the set of all uniform clauses
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable (f : (Fin d × U) ↪ Fin n)


def slot (e : Edge d k) := e.val.orderEmbOfFin (mem_powersetCard.mp e.property).2

omit [DecidableEq U] [Fintype U] in
theorem slot_injective (e : Edge d k) (v : Grid (Fin k) U) :
    Injective (fun i => f (slot e i, v i)) :=
  fun _ _ h => (slot e).injective (Prod.mk.inj (f.injective h)).1

def tile (e : Edge d k) (v : Grid (Fin k) U) : Edge n k :=
  ⟨univ.image (fun i => f (slot e i,v i)),mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_image_of_injective _ (slot_injective f e v)]
    simp⟩⟩

omit [DecidableEq U] [Fintype U] in
theorem pattern_of_tile (e : Edge d k) (v : Grid (Fin k) U) (a : Fin d) :
    a ∈ e.val ↔ ∃ u, f (a,u) ∈ (tile f e v).val := by
  constructor
  · intro ha
    rw [←e.val.image_orderEmbOfFin_univ (mem_powersetCard.mp e.property).2] at ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨v i,mem_image_of_mem _ (mem_univ i)⟩
  rintro ⟨u,h⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  rw [←(Prod.mk.inj (f.injective hi)).1]
  exact e.val.orderEmbOfFin_mem _ _

omit [DecidableEq U] [Fintype U] in
theorem tile_injective : Injective (uncurry (tile (k:=k) f)) := by
  rintro ⟨e,v⟩ ⟨e',w⟩ h
  change tile f e v = tile f e' w at h
  have he : e = e' := by
    apply Subtype.ext
    ext a
    rw [pattern_of_tile f e v,pattern_of_tile f e' w,h]
  subst e'
  suffices v = w from congrArg (Prod.mk e) this
  ext i
  have hi : f (slot e i,v i) ∈ (tile f e w).val := h ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  obtain ⟨a,b⟩ := Prod.mk.inj (f.injective hj)
  obtain rfl := (slot e).injective a
  exact b.symm

def spareEdges (k : ℕ) := (univ : Finset (Edge n k)) \ univ.image (uncurry (tile f))

omit [DecidableEq U] in
theorem tile_count (k : ℕ) :
    (spareEdges f k).card + d.choose k * (Fintype.card U)^k = n.choose k := by
  have h := card_sdiff_add_card_eq_card (subset_univ (univ.image (uncurry (tile (k:=k) f))))
  rw [card_image_of_injective _ (tile_injective f),card_univ,card_univ,Fintype.card_prod,
    edge_count,edge_count] at h
  simpa [Grid,spareEdges] using h

omit [DecidableEq U] in
theorem total_volume (k : ℕ) :
    ((spareEdges f k).card:ℝ) + d.choose k * slice (Fin k) U = n.choose k := by
  simp only [slice,Fintype.card_fin]
  exact_mod_cast tile_count f k

def panel (x : Edge n k → Bool) (e : Edge d k) (v : Grid (Fin k) U) :=
  x (tile f e v)

theorem panels (μ : Law Bool) :
    (μ.iid (Edge n k)).Carries (panel f) ((μ.iid (Grid (Fin k) U)).iid (Edge d k)) :=
  μ.reshape (tile_injective f)

end
end Typical.Boxes
