import PivotExtract

/-!
# Pulling a graph back to a set of free vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def pull (W : Finset (Fin n)) (J : Host m) (f : Fin n → Fin m) :=
  (powersetCard 2 W).filter (fun E => E.image f ∈ J)

theorem pull_props (h : C ⊆ pull W J f) :
    C ⊆ pairs n ∧ vertices C ⊆ W ∧ respects C J f := by
  constructor
  · intro E he
    exact mem_powersetCard.mpr
      ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp (h he)).1).2⟩
  refine ⟨?_,fun _ he => (mem_filter.mp (h he)).2⟩
  intro x hx
  obtain ⟨E,he,hy⟩ := mem_biUnion.mp hx
  exact (mem_powersetCard.mp (mem_filter.mp (h he)).1).1 hy

def pushGraph (C : Host n) (f : Fin n → Fin m) := C.image (Finset.image f)

theorem push_vertices (C : Host n) (f : Fin n → Fin m) :
    vertices (pushGraph C f) = (vertices C).image f := by
  ext v
  simp [pushGraph,vertices]
  aesop

theorem image_reflect (hi : Set.InjOn f W) (hs : S ⊆ W) (ht : T ⊆ W)
    (h : S.image f ⊆ T.image f) : S ⊆ T := by
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_image.mp (h (mem_image_of_mem f hx))
  rwa [hi (hs hx) (ht hy) he.symm]

theorem push_card (hi : Set.InjOn f W) (hs : vertices C ⊆ W) :
    (pushGraph C f).card = C.card := by
  apply card_image_of_injOn
  intro S hS T hT he
  have h₁ := (supported hS).trans hs
  have h₂ := (supported hT).trans hs
  exact Subset.antisymm (image_reflect hi h₁ h₂ (le_of_eq he))
    (image_reflect hi h₂ h₁ (le_of_eq he.symm))

theorem pull_one (hi : Set.InjOn f W) (h : C ⊆ pull W J f) (ho : One J ρ) : One C ρ := by
  intro F hf hn
  obtain ⟨_,hs,hr⟩ := pull_props (hf.trans h)
  have ht : pushGraph F f ⊆ J := image_subset_iff.mpr hr
  have h' := ho _ ht (hn.image _)
  rw [push_card hi hs,push_vertices,card_image_of_injOn (hi.mono (show
    (vertices F : Set (Fin n)) ⊆ W from hs))] at h'
  exact h'

end
end Flagship.Containers.Routing.Universality.Pivot
