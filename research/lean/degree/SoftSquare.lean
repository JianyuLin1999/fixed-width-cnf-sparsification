import SoftJoin

/-!
# A square array of independent copies sharing pairs with one edge
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

abbrev Index (l : ℕ) := Fin l × Fin l
abbrev Port (V : Type) (l : ℕ) := (Finset V × Fin l) ⊕ (Finset V × Fin l)
abbrev Site (V : Type) (l : ℕ) := Port V l ⊕ (Index l × V)

/-- Keep equality on sets of sites consistent with the instance used by abstract copies. -/
scoped instance (priority := 1150) siteSetEq (V : Type) [DecidableEq V] (l : ℕ) :
    DecidableEq (Finset (Site V l)) := fun S T => Finset.decidableEq S T

def tag (i : Index l) : V ↪ Site V l :=
  ⟨fun v => Sum.inr (i,v),by intro x y; simp⟩

def left (i : Index l) (E : Finset V) : Site V l := Sum.inl (Sum.inl (E,i.1))
def right (i : Index l) (E : Finset V) : Site V l := Sum.inl (Sum.inr (E,i.2))
def entry (i : Index l) (E : Finset V) :=
  insert (left i E) (insert (right i E) (E.map (tag i)))

def center (V : Type) [Fintype V] [DecidableEq V] (l : ℕ) : Finset (Site V l) :=
  (univ : Finset (Port V l)).image Sum.inl

def body (H : Graph V) (l : ℕ) :=
  (univ : Finset (Index l)).biUnion (fun i => H.image (entry i))

def array [Fintype V] (H : Graph V) (l : ℕ) := insert (center V l) (body H l)

variable {i j : Index l}

theorem length (i : Index l) (E : Finset V) : (entry i E).card = E.card + 2 := by
  simp [entry,card_insert_of_notMem,left,right,tag,mem_map]

theorem on_center [Fintype V] (i : Index l) (E : Finset V) :
    center V l ∩ entry i E = {left i E,right i E} := by
  ext z
  rcases z with (p|p) <;> simp [center,entry,left,right,tag,mem_map]

theorem same (i : Index l) (h : E ≠ F) :
    entry i E ∩ entry i F = (E ∩ F).map (tag i) := by
  rw [Finset.map_inter]
  ext z
  rcases z with ((p|p)|⟨j,v⟩)
  · simp [entry,left,right,tag,mem_map]
    rintro rfl
    simp [h]
  · simp [entry,left,right,tag,mem_map]
    rintro rfl
    simp [h]
  · simp [entry,left,right,tag,mem_map]

theorem patch (H : Graph V) (i : Index l) :
    Patch H (entry i) 2 (tag i) :=
  ⟨fun E _ => length i E,fun _ _ _ _ => same i⟩

end
end Flagship.Containers.Routing.Soft.Families
