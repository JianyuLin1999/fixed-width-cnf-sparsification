import FiberSpace

/-!
# The price of a cover seen from one copy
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

variable {D : Finset (V × ℕ)} {J' : Graph (V × ℕ)}

def onPage (A : Finset V) (j : ℕ) (D : Finset (V × ℕ)) :=
  ∀ z ∈ D, z.1 ∈ A → z.2 = j

theorem on_page (hs : D ⊆ E.image (tag A j)) : onPage A j D := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hz)
  rw [tag_val]
  exact fun ha => if_pos ha

theorem project_subset (hs : D ⊆ E.image (tag A j)) : D.image Prod.fst ⊆ E := by
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (hs hz)
  exact hv

theorem inject (hs : D ⊆ E.image (tag A j)) :
    Set.InjOn Prod.fst (D : Set (V × ℕ)) := by
  intro x hx y hy he
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hx)
  obtain ⟨v,_,rfl⟩ := mem_image.mp (hs hy)
  exact congrArg (tag A j) (show i = v from he)

theorem projected (hg : Covers J' (pile A m H)) (hj : j < m) :
    Covers ((J'.filter (onPage A j)).image fun D => D.image Prod.fst) H := by
  constructor
  · intro E he
    obtain ⟨D,hd,hs⟩ := hg.1 _ (in_pile.mpr ⟨j,hj,E,he,rfl⟩)
    exact ⟨_,mem_image.mpr ⟨D,mem_filter.mpr ⟨hd,on_page hs⟩,rfl⟩,project_subset hs⟩
  intro F hf
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
  obtain ⟨hn,L,hl,hs⟩ := hg.2 D (mem_filter.mp hd).1
  obtain ⟨l,_,E,he,rfl⟩ := in_pile.mp hl
  exact ⟨hn.image _,E,he,project_subset hs⟩

def tagCost (A : Finset V) (q w : ℝ) (F : Finset V) := ∏ i ∈ F, split A q w i

theorem tagCost_nn (hq : 0 ≤ q) (hw : 0 ≤ w) (A F : Finset V) :
    0 ≤ tagCost A q w F := by
  apply prod_nonneg
  intro i _
  unfold split
  split <;> assumption

theorem row_cost (hg : Covers J' (pile A m H)) (hj : j < m)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (hl : Vertex.Lower (tagCost A q w) T H) :
    T ≤ ∑ D ∈ J', if onPage A j D then ∏ z ∈ D, rate A q w z else 0 := by
  rw [←sum_filter]
  refine (hl _ (projected hg hj)).trans ?_
  refine (sum_image_le_of_nonneg (f:=tagCost A q w) (fun F _ => tagCost_nn hq hw A F)).trans ?_
  apply le_of_eq
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨_,L,hl,hs⟩ := hg.2 D (mem_filter.mp hd).1
  obtain ⟨l,_,E,_,rfl⟩ := in_pile.mp hl
  rw [tagCost,prod_image (inject hs)]
  rfl

end
end Flagship.Containers.Routing.Fibers
