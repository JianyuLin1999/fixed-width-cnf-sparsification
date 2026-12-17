import MacroTiles

/-!
# Exact clause semantics of a tile, including rectangles with empty sides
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


def holds (e : Edge n k) (y : Assignment (Fin n)) := ∃ i ∈ e.val, y i = true

def host (x : Edge n k → Bool) : Graph n k := univ.filter fun e => x e = false

def formula (x : Edge n k → Bool) : CNF (Fin n) := ProjectedDictionary.input (host x)

theorem exact_meaning (x : Edge n k → Bool) (y : Assignment (Fin n)) :
    Sat (formula x) y ↔ ∀ e, x e = true → holds e y := by
  constructor
  · intro h e he
    obtain ⟨l,hl,hh⟩ := h _ (mem_image_of_mem _ (show e ∈ univ \ host x by simp [host,he]))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact ⟨i,hi,hh⟩
  intro h C hc
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  obtain ⟨i,hi,hx⟩ := h e (by simpa [host] using he)
  exact ⟨_,mem_image_of_mem _ hi,hx⟩

def direct (e : Edge n k) : Book (Fin n) := e.val.image fun i => {i}

theorem direct_ok (e : Edge n k) (y : Assignment (Fin n)) :
    accept (direct e) y ↔ holds e y := by simp [accept,direct,holds,validSide]

def relocate (a : Fin d) (S : Finset U) := S.image fun u => f (a,u)

def liftBox (e : Edge d k) (A : Rect (Fin k) U) : Book (Fin n) :=
  univ.image (fun i => relocate f (slot e i) (A i))

omit [Fintype U] [DecidableEq U] in
theorem lift_semantics (e : Edge d k) (A : Rect (Fin k) U) (y : Assignment (Fin n)) :
    accept (liftBox f e A) y ↔ ∀ v ∈ cells A, holds (tile f e v) y := by
  constructor
  · rintro ⟨S,hS,he⟩ v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    exact ⟨f (slot e i,v i),mem_image_of_mem _ (mem_univ i),
      he _ (mem_image_of_mem _ (mem_cells.mp hv i))⟩
  intro h
  by_contra h'
  have hh : ∀ i, ∃ u ∈ A i, y (f (slot e i,u)) ≠ true := by
    intro i
    by_contra! hh
    apply h'
    refine ⟨_,mem_image_of_mem _ (mem_univ i),?_⟩
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact hh u hu
  choose v hv hf using hh
  obtain ⟨a,ha,he⟩ := h v (mem_cells.mpr hv)
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact hf i he

variable (R : Rule (Fin k) U)

def localTests (x : Edge n k → Bool) (e : Edge d k) : System (Fin n) :=
  (R.play (panel f x e)).image (liftBox f e)

theorem local_ok (x : Edge n k → Bool) (e : Edge d k) (y : Assignment (Fin n)) :
    passesAll (localTests f R x e) y ↔
      ∀ v, x (tile f e v) = true → holds (tile f e v) y := by
  constructor
  · intro h v hv
    obtain ⟨A,hA,he⟩ := mem_biUnion.mp ((R.out (panel f x e) v).mpr hv)
    exact (lift_semantics _ _ _ _).mp (h _ (mem_image_of_mem _ hA)) v he
  intro h T ht
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
  exact (lift_semantics _ _ _ _).mpr fun v hv => h v
    ((R.out _ v).mp (mem_biUnion.mpr ⟨A,hA,hv⟩))

end
end Typical.Boxes
