import RepairPairs
import RepairHoles

/-!
# Ordered mass calculations for a graph difference
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem links_sum (H : Graph V) (w : V → ℝ) (A B : Finset V) :
    links H w A B = ∑ i ∈ A, ∑ j ∈ B, if ({i,j} : Finset V) ∈ H then w i*w j else 0 := by
  simp only [links,crossCost,deg,adj,sum_filter,Finset.mul_sum,mul_ite,mul_zero]

theorem links_vanish (w : V → ℝ) (h : ∀ i ∈ A, ∀ j ∈ B, ({i,j} : Finset V) ∉ H) :
    links H w A B = 0 := by
  rw [links_sum]
  exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg (h _ hi _ hj)

theorem links_keep (w : V → ℝ) (H : Graph V)
    (h : ∀ i ∈ A, ∀ j ∈ B, ({i,j} : Finset V) ∉ G) :
    links (H \ G) w A B = links H w A B := by
  rw [links_sum,links_sum]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    simp [mem_sdiff,h _ hi _ hj]

theorem links_complement (w : V → ℝ) (H : Graph V)
    (h : ∀ i ∈ A, ∀ j ∈ B, ({i,j} : Finset V) ∈ G) :
    links (G \ H) w A B = holes H w A B := by
  rw [holes,eq_sub_iff_add_eq,links_sum,links_sum,vol,vol,Finset.sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  by_cases hh : ({i,j} : Finset V) ∈ H <;> simp [mem_sdiff,h _ hi _ hj,hh]

theorem rectangle_left (hd : Disjoint A B) :
    ∀ i ∈ A, ∀ j ∈ A, ({i,j} : Finset V) ∉ rectangle A B := by
  intro i hi j hj h
  obtain ⟨x,_,y,hy,he⟩ := rectangle_mem.mp h
  have ht : ({i,j} : Finset V) ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
  exact disjoint_left.mp hd (ht (by rw [he]; simp)) hy

theorem rectangle_symm (A B : Finset V) : rectangle A B = rectangle B A := by
  ext E
  rw [rectangle_mem,rectangle_mem]
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩
    exact ⟨j,hj,i,hi,pair_comm _ _⟩
  rintro ⟨i,hi,j,hj,rfl⟩
  exact ⟨j,hj,i,hi,pair_comm _ _⟩

theorem rectangle_right (hd : Disjoint A B) :
    ∀ i ∈ B, ∀ j ∈ B, ({i,j} : Finset V) ∉ rectangle A B := by
  rw [rectangle_symm]
  exact rectangle_left hd.symm

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
