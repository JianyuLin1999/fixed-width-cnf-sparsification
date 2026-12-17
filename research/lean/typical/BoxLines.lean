import Calibrate

/-!
# Lifting one action to a family of disjoint fibers in a larger product
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


def gridPair (u : Grid J U) (v : Grid J V) : Grid J (U × V) := fun j => (u j,v j)

def left (w : Grid J (U × V)) : Grid J U := fun j => (w j).1
def right (w : Grid J (U × V)) : Grid J V := fun j => (w j).2

omit [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem grid_eta (w : Grid J (U × V)) : gridPair (left w) (right w) = w := rfl

def byRows (x : Picture J (U × V)) (v : Grid J V) (u : Grid J U) := x (gridPair u v)

def extendU (v : Grid J V) (A : Rect J U) : Rect J (U × V) :=
  fun j => (A j).image (fun u => (u,v j))

def extendV (u : Grid J U) (A : Rect J V) : Rect J (U × V) :=
  fun j => (A j).image (fun v => (u j,v))

omit [Fintype U] [Fintype V] in
theorem extendU_mem (w : Grid J (U × V)) (v : Grid J V) (A : Rect J U) :
    w ∈ cells (extendU v A) ↔ right w = v ∧ left w ∈ cells A := by
  simp only [mem_cells,extendU,mem_image]
  constructor
  · intro h
    constructor
    · exact funext fun j => by obtain ⟨_,_,he⟩ := h j;exact (congrArg Prod.snd he).symm
    intro j
    obtain ⟨u,hu,he⟩ := h j
    change (w j).1 ∈ A j
    rw [←he]
    exact hu
  intro h j
  exact ⟨left w j,h.2 j,by rw [←h.1];rfl⟩

omit [Fintype U] [Fintype V] in
theorem extendV_mem (w : Grid J (U × V)) (u : Grid J U) (A : Rect J V) :
    w ∈ cells (extendV u A) ↔ left w = u ∧ right w ∈ cells A := by
  simp only [mem_cells,extendV,mem_image]
  constructor
  · intro h
    constructor
    · exact funext fun j => by obtain ⟨_,_,he⟩ := h j;exact (congrArg Prod.fst he).symm
    intro j
    obtain ⟨v,hv,he⟩ := h j
    change (w j).2 ∈ A j
    rw [←he]
    exact hv
  intro h j
  exact ⟨right w j,h.2 j,by rw [←h.1];rfl⟩

def horizontal (P : Grid J V → Pack J U) := univ.biUnion fun v => (P v).image (extendU v)
def vertical (Q : Grid J U → Pack J V) := univ.biUnion fun u => (Q u).image (extendV u)

omit [Fintype U] in
theorem paint_rows (P : Grid J V → Pack J U) (w : Grid J (U × V)) :
    w ∈ paint (horizontal P) ↔ left w ∈ paint (P (right w)) := by
  simp [horizontal,paint,-mem_cells,extendU_mem]


omit [Fintype V] in
theorem paint_cols (Q : Grid J U → Pack J V) (w : Grid J (U × V)) :
    w ∈ paint (vertical Q) ↔ right w ∈ paint (Q (left w)) := by
  simp [vertical,paint,-mem_cells,extendV_mem]


omit [Fintype U] in
theorem horizontal_card (P : Grid J V → Pack J U) :
    (horizontal P).card ≤ ∑ v, (P v).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

omit [Fintype V] in
theorem vertical_card (Q : Grid J U → Pack J V) :
    (vertical Q).card ≤ ∑ u, (Q u).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

end
end Typical.Boxes
