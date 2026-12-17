import CellsBound

/-!
# Coordinate rows on strings over a doubled alphabet
-/
namespace Flagship.Containers.Routing.Cross.Dense.Cells.Grid
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {x y z : B} {i j : I}
variable {k m l r t n d : ℕ} {q p a b : ℝ}


abbrev Words (I B : Type) := I → B × Bool
abbrev Id (I B : Type) := Σ i : I, {j : I // j ≠ i} → B × Bool

def context (w : Words I B) (i : I) : Id I B := ⟨i,fun j => w j.val⟩
def plug (s : Id I B) (x : B) (b : Bool) : Words I B :=
  fun j => if h : j = s.1 then (x,b) else s.2 ⟨j,h⟩
def net (s : Id I B) : Row B (Words I B) := fun x => {plug s x false,plug s x true}

omit [Fintype B] [DecidableEq B] [Fintype I] in
theorem slot (s : Id I B) (x : B) (b : Bool) : plug s x b s.1 = (x,b) := by simp [plug]

omit [Fintype B] [DecidableEq B] [Fintype I] in
theorem plug_index (s : Id I B) (x : B) (b : Bool) :
    context (plug s x b) s.1 = s := by
  rcases s with ⟨i,f⟩
  unfold context
  congr 1
  funext j
  exact dif_neg j.2

omit [Fintype B] in
theorem blocks (s : Id I B) : Blocks (net s) := by
  constructor
  · intro x
    apply card_pair
    intro h
    have he := congrFun h s.1
    simp [slot] at he
  · intro x y h
    apply disjoint_left.mpr
    intro v hv hv'
    simp only [net,mem_insert,mem_singleton] at hv hv'
    rcases hv with hv|hv <;> rcases hv' with hv'|hv' <;>
      have hh := congrFun (hv.symm.trans hv') s.1 <;> simp [slot,h] at hh

theorem row_iff (s : Id I B) (w : Words I B) :
    w ∈ site (net s) ↔ context w s.1 = s := by
  constructor
  · intro hw
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hw
    simp only [net,mem_insert,mem_singleton] at hx
    rcases hx with h|h <;> subst w <;> exact plug_index ..
  · rcases s with ⟨i,f⟩
    intro hh
    change context w i = _ at hh
    rw [←hh]
    have he : plug (context w i) (w i).1 (w i).2 = w := by
      funext j
      by_cases h : j = i
      · subst j; simp [plug,context]
      · simp [plug,context,h]
    refine mem_biUnion.mpr ⟨(w i).1,mem_univ _,?_⟩
    cases h : (w i).2 with
    | false => rw [h] at he; exact mem_insert.mpr (Or.inl he.symm)
    | true => rw [h] at he; exact mem_insert.mpr (Or.inr (mem_singleton.mpr he.symm))

end
end Flagship.Containers.Routing.Cross.Dense.Cells.Grid
