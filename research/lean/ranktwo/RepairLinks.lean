import BendPaths

/-!
# Vertex mass and ordered edge weight between two sets
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

def vol (w : V → ℝ) (A : Finset V) := ∑ i ∈ A, w i

def links (H : Graph V) (w : V → ℝ) (A B : Finset V) :=
  crossCost H A B w w

omit [DecidableEq V] in
theorem vol_nn (hw : ∀ i, 0 < w i) (A : Finset V) : 0 ≤ vol w A :=
  sum_nonneg fun i _ => (hw i).le

omit [DecidableEq V] in
theorem vol_mono (hw : ∀ i, 0 < w i) (hs : A ⊆ B) : vol w A ≤ vol w B :=
  sum_le_sum_of_subset_of_nonneg hs fun v _ _ => (hw v).le

theorem vol_add (hd : Disjoint A B) (w : V → ℝ) :
    vol w (A ∪ B) = vol w A + vol w B := sum_union hd

theorem vol_sub (hs : A ⊆ B) (w : V → ℝ) : vol w (B \ A) + vol w A = vol w B :=
  sum_sdiff hs

theorem links_symm (H : Graph V) (w : V → ℝ) (A B : Finset V) :
    links H w A B = links H w B A := cross_symm H A B w w

theorem links_nn (hw : ∀ i, 0 < w i) (H : Graph V) (A B : Finset V) :
    0 ≤ links H w A B :=
  sum_nonneg fun i _ => mul_nonneg (hw i).le (degree_nn hw H B i)

theorem links_lower (hw : ∀ i, 0 < w i) (H : Graph V) (hs : A ⊆ B) (C : Finset V) :
    links H w A C ≤ links H w B C :=
  sum_le_sum_of_subset_of_nonneg hs fun i _ _ => mul_nonneg (hw i).le (degree_nn hw H C i)

theorem links_mono (hw : ∀ i, 0 < w i) (H : Graph V) (hs : A ⊆ B) (ht : C ⊆ D) :
    links H w A C ≤ links H w B D := by
  refine (links_lower hw H hs C).trans ?_
  rw [links_symm H w B C,links_symm H w B D]
  exact links_lower hw H ht B

theorem links_cap (hw : ∀ i, 0 < w i) (H : Graph V) (A B : Finset V) :
    links H w A B ≤ vol w A * vol w B := by
  rw [vol,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (vol_mono hw (adj_sub H B i)) (hw i).le

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
