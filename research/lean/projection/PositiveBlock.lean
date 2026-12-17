import PoolMarks

/-!
# An incidence block using only pairwise conditions and positive clauses

A hidden position represents a slot address or the role of a pool.
A state has l distinct representatives. Any nonempty zero subset
of its representatives selects it. All original coordinates below
are visible, including the state positions.
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l : ℕ}

abbrev Hidden (r d w : ℕ) := Fin w ⊕ Pool r d
abbrev State (r d w : ℕ) := (Fin w × Tag r d) ⊕ (Pool r d × Option (Fin w))
abbrev Var (r d g w l : ℕ) := (State r d w × Fin l) ⊕ (Pool r d × Fin g)
abbrev Zeros (r d g w l : ℕ) := Finset (Var r d g w l)
abbrev Guess (r d w : ℕ) := Hidden r d w → State r d w
abbrev Flags (r d w l : ℕ) := Hidden r d w → Finset (Fin l)

def owner : State r d w → Hidden r d w := Sum.map Prod.fst Prod.fst

def agrees : State r d w → State r d w → Prop
  | .inl (i,x), .inl (j,y) => i ≠ j → Mixing.compatible x.val y.val
  | .inl (i,x), .inr (p,u) => u = some i ↔ p = pool x p.1
  | .inr _, _ => True

def permits : State r d w → Pool r d → Prop
  | .inl _, _ => True
  | .inr (p,u), p' => p = p' → u ≠ none

def Pair : Var r d g w l → Var r d g w l → Prop
  | .inl (a,_), .inl (b,_) => (owner a = owner b → a = b) ∧ agrees a b
  | .inl (a,_), .inr (p,_) => permits a p
  | .inr _, .inl _ => True
  | .inr (p,i), .inr (p',j) => p = p' → i = j

def OK (Z : Zeros r d g w l) := ∀ a ∈ Z, ∀ b ∈ Z, Pair a b

def bases (r d g w l k : ℕ) : Finset (Zeros r d g w l) :=
  univ.filter fun Z => OK Z ∨ Z.card < k

@[simp] theorem base_iff {k : ℕ} {Z : Zeros r d g w l} :
    Z ∈ bases r d g w l k ↔ OK Z ∨ Z.card < k := by simp [bases]

def point (b : Core r d g) (j : Fin r) : Var r d g w l :=
  .inr (pool b.1 j,b.2 j)

theorem point_inj (b : Core r d g) :
    Function.Injective (point (w:=w) (l:=l) b) := by
  intro i j h
  exact congrArg (fun a => a.1.1) (Sum.inr.inj h)

def label (Z : Zeros r d g w l) : Finset (Core r d g) :=
  univ.filter fun b => ∀ i, point b i ∈ Z

def frame (f : Guess r d w) (b : Flags r d w l) (m : Marks r d g) : Zeros r d g w l :=
  univ.filter (fun v => match v with
    | .inl (s,t) => f (owner s) = s ∧ t ∈ b (owner s)
    | .inr (p,j) => m p = some j)

@[simp] theorem frame_state {f : Guess r d w} {b : Flags r d w l} {m : Marks r d g}
    {s : State r d w} {t : Fin l} :
    Sum.inl (s,t) ∈ frame f b m ↔ f (owner s) = s ∧ t ∈ b (owner s) := by simp [frame]

@[simp] theorem frame_point {f : Guess r d w} {b : Flags r d w l} {m : Marks r d g}
    {p : Pool r d} {j : Fin g} :
    Sum.inr (p,j) ∈ frame f b m ↔ m p = some j := by simp [frame]

theorem frame_labels (f : Guess r d w) (b : Flags r d w l) (m : Marks r d g) :
    label (frame f b m) = onPoints m := by ext; simp [label,point,onPoints]

end
end Robust.Design
