import OrderSymmetry

/-!
# Restrictions and stable ordering with a prescribed initial set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

def part (A : Finset V) (P : Finset (Finset V)) := P.image (fun G => G ∩ A)

def early (B : Finset V) (P : Finset (Finset V)) :=
  part B P ∪ P.image (fun G => B ∪ G)

theorem Run.part_all (h : Run W P) (A : Finset V) :
    Run (W ∩ A) (part A P) := by
  induction h with
  | empty => simp [part];exact .empty
  | @grow W P v h hv ih =>
    rw [part,image_insert]
    by_cases ha : v ∈ A
    · rw [insert_inter_of_mem ha]
      exact .grow ih (fun he => hv (mem_inter.mp he).1)
    rw [show insert v W ∩ A = W ∩ A by ext y; by_cases y = v <;> simp_all,
      insert_eq_of_mem (show W ∩ A ∈ P.image (fun G => G ∩ A) from ih.last)]
    exact ih

theorem Run.restrict (h : Run W P) (ha : A ⊆ W) : Run A (part A P) := by
  simpa only [inter_eq_right.mpr ha] using h.part_all A

theorem Run.attach (h : Run W P) (hq : Run B Q) :
    Run (B ∪ W) (Q ∪ P.image (fun G => B ∪ G)) := by
  induction h with
  | empty => simpa [union_insert,insert_eq_of_mem hq.last] using hq
  | @grow W P v hp hv ih =>
    rw [image_insert,union_insert,union_insert]
    by_cases hb : v ∈ B
    · have h₀ : v ∈ B ∪ W := mem_union_left _ hb
      rw [insert_eq_of_mem h₀,insert_eq_of_mem ih.last]
      exact ih
    exact .grow ih (by simp [hb,hv])

theorem Run.first_block (h : Run W P) (hb : B ⊆ W) : Run W (early B P) := by
  simpa only [union_eq_right.mpr hb,early] using h.attach (h.restrict hb)

theorem early_split (E : Finset V) :
    E ∈ early B P ↔ E ∈ part B P ∨ ∃ G ∈ P, B ∪ G = E := by
  rw [early,mem_union,mem_image]

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
