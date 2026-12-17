import ReuseSigns

/-!
# Two vertices have at most one common neighbour
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

theorem via {x y : Node d} (h : ({x,y} : Finset (Node d)) ∈ arcs target) :
    ∃ a, move x a = y := by
  obtain ⟨⟨z,i⟩,_,he⟩ := mem_image.mp h
  change ({z,target z i} : Finset (Node d)) = {x,y} at he
  have hx : x ∈ ({z,target z i} : Finset (Node d)) := he.symm ▸ mem_insert_self _ _
  rcases mem_insert.mp hx with h|h
  · subst x
    have h' : target z i ∈ ({z,y} : Finset (Node d)) := he ▸ by simp
    exact ⟨(z.1,i),mem_singleton.mp ((mem_insert.mp h').resolve_left (no_fixed _ _).symm)⟩
  have ht := mem_singleton.mp h
  subst x
  have h' : z ∈ ({target z i,y} : Finset (Node d)) := he ▸ mem_insert_self _ _
  have hy : z = y := mem_singleton.mp ((mem_insert.mp h').resolve_left (no_fixed _ _))
  exact ⟨(z.1,i),(undo z (z.1,i)).trans hy⟩

theorem common {x y : Node d} {a b c e : Axis d} (h : x ≠ y)
    (hab : move x a = move y b) (hce : move x c = move y e) : a = c := by
  have hs : x.1 = y.1 := by simpa [move] using congrArg Prod.fst hab
  have he : a ≠ b := by
    intro h'
    subst b
    have ha := congrArg (fun z => move z a) hab
    exact h (by simpa only [undo] using ha)
  have h₁ : x.2 a + sign x.1 = y.2 a := by
    simpa [move,he] using congrArg (fun z : Node d => z.2 a) hab
  by_contra h'
  have h₂ := congrArg (fun z : Node d => z.2 a) hce
  by_cases hr : a = e
  · have ht : x.2 a = y.2 a + sign x.1 := by
      simpa [move,h',hr.symm,←hs] using h₂
    have hu : sign x.1 = -sign x.1 := by
      rw [←add_right_inj (x.2 a),h₁]
      linear_combination -ht
    exact sign_ne_neg _ hu
  · have ht : x.2 a = y.2 a := by simpa [move,h',hr] using h₂
    rw [←ht] at h₁
    exact sign_ne _ (add_left_cancel (h₁.trans (add_zero _).symm))

theorem no_square (d : ℕ) : Thin (arcs (target (d:=d))) := by
  constructor
  · intro x hx
    have hh := (arc_two no_fixed).sizes {x} hx
    simp at hh
  · intro x y z w h hz hw hz' hw'
    obtain ⟨a,ha⟩ := via hz
    obtain ⟨b,hb⟩ := via hz'
    obtain ⟨c,hc⟩ := via hw
    obtain ⟨e,he⟩ := via hw'
    rw [←ha,←hc,common h (ha.trans hb.symm) (hc.trans he.symm)]

end
end Flagship.Containers.Routing.Reused.Hierarchy
