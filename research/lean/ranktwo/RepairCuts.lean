import RepairLinks

/-!
# Accounting for edges after splitting the ground set
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

theorem links_add (hd : Disjoint A B) (H : Graph V) (w : V → ℝ) (C : Finset V) :
    links H w (A ∪ B) C = links H w A C + links H w B C := sum_union hd

theorem links_add_right (hd : Disjoint A B) (H : Graph V) (w : V → ℝ) (C : Finset V) :
    links H w C (A ∪ B) = links H w C A + links H w C B := by
  rw [links_symm,links_add hd,links_symm H w A,links_symm H w B]

theorem links_sub (hs : A ⊆ B) (H : Graph V) (w : V → ℝ) (C : Finset V) :
    links H w (B \ A) C + links H w A C = links H w B C := sum_sdiff hs

theorem links_sub_right (hs : A ⊆ B) (H : Graph V) (w : V → ℝ) (C : Finset V) :
    links H w C (B \ A) + links H w C A = links H w C B := by
  rw [links_symm,links_symm H w C A,links_symm H w C B,links_sub hs]

theorem links_union (hd : Disjoint A B) (H : Graph V) (w : V → ℝ) :
    links H w (A ∪ B) (A ∪ B) = links H w A A + links H w B B + 2*links H w A B := by
  rw [links_add hd,links_add_right hd,links_add_right hd,links_symm H w B A]
  ring

theorem links_off (hs : A ⊆ W) (H : Graph V) (w : V → ℝ) :
    links H w W W = links H w A A + links H w (W \ A) (W \ A) + 2*links H w A (W \ A) := by
  have h := links_union (A:=A) (B:=W \ A) disjoint_sdiff_self_right H w
  rwa [union_sdiff_of_subset hs] at h

theorem links_point (H : Graph V) (w : V → ℝ) (A : Finset V) (i : V) :
    links H w {i} A = w i * deg H A w i := by simp [links,crossCost]

theorem links_empty (H : Graph V) (w : V → ℝ) (A : Finset V) :
    links H w ∅ A = 0 := by simp [links,crossCost]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
