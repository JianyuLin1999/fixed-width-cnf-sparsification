import ReuseUpper

/-!
# A bipartite graph built from signed coordinate steps
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

abbrev Axis (d : ℕ) := Bool × Fin d
abbrev Node (d : ℕ) := Bool × (Axis d → ZMod 3)
def sign (s : Bool) : ZMod 3 := if s then -1 else 1

def move (x : Node d) (a : Axis d) : Node d :=
  (!x.1,fun b => x.2 b + if b = a then sign x.1 else 0)

def target (x : Node d) (i : Fin d) := move x (x.1,i)

theorem neg_sign (s : Bool) : sign (!s) = -sign s := by cases s <;> simp [sign]
theorem sign_ne (s : Bool) : sign s ≠ 0 := by cases s <;> decide
theorem sign_ne_neg (s : Bool) : sign s ≠ -sign s := by cases s <;> decide

theorem undo (x : Node d) (a : Axis d) : move (move x a) a = x := by
  apply Prod.ext
  · exact Bool.not_not _
  funext b
  by_cases h : b = a <;> simp [move,h,neg_sign]

theorem coordinates (x : Node d) : Injective (move x) := by
  intro i j he
  by_contra hij
  have h := congrArg (fun z : Node d => z.2 i) he
  simp [move,hij,sign_ne] at h

theorem no_fixed (x : Node d) (i : Fin d) : x ≠ target x i :=
  fun h => Bool.not_ne_self x.1 (congrArg Prod.fst h.symm)

theorem target_inj (i : Fin d) : Injective (fun x : Node d => target x i) := by
  intro x y he
  have h₁ : x.1 = y.1 := by
    have hh := congrArg Prod.fst he
    simpa [target,move] using hh
  change move x (x.1,i) = move y (y.1,i) at he
  rw [h₁] at he
  have h₂ := congrArg (fun z => move z (y.1,i)) he
  simpa only [undo] using h₂

theorem no_reverse (x : Node d) (i j : Fin d) : target (target x i) j ≠ x := by
  intro h
  have he := (coordinates (target x i)) (show move (target x i) ((target x i).1,j) =
    move (target x i) (x.1,i) by rw [show move (target x i) (x.1,i) = x from undo x _]; exact h)
  exact Bool.not_ne_self x.1 (congrArg Prod.fst he)

theorem orient_unique : Injective (edge (target (d:=d))) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  change ({x,target x i} : Finset (Node d)) = {y,target y j} at he
  have hm : x ∈ ({y,target y j} : Finset (Node d)) := he ▸ mem_insert_self _ _
  rcases mem_insert.mp hm with hx|hx
  · subst y
    have hh : target x i ∈ ({x,target x j} : Finset (Node d)) := he ▸ by simp
    have hh' : target x i = target x j :=
      mem_singleton.mp ((mem_insert.mp hh).resolve_left (no_fixed _ _).symm)
    have hij : i = j := congrArg Prod.snd (coordinates x hh')
    rw [hij]
  have hx' := mem_singleton.mp hx
  subst x
  have hm : y ∈ ({target y j,target (target y j) i} : Finset (Node d)) := he.symm ▸ by simp
  exact (no_reverse y j i (mem_singleton.mp
    ((mem_insert.mp hm).resolve_left (no_fixed _ _))).symm).elim

end
end Flagship.Containers.Routing.Reused.Hierarchy
