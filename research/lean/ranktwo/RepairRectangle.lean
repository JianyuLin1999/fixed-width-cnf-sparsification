import RepairKernel

/-!
# Complete bipartite blocks with arbitrary side masses
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

open scoped FinsetFamily

def rectangle (A B : Finset V) := singles A ⊻ singles B

theorem rectangle_rank (hd : Disjoint A B) : ranked (rectangle A B) (A ∪ B) 2 :=
  joined_rank hd (sites_rank A) (sites_rank B)

theorem rectangle_mem :
    E ∈ rectangle A B ↔ ∃ i ∈ A, ∃ j ∈ B, E = {i,j} := by
  constructor
  · intro h
    obtain ⟨X,hx,Y,hy,rfl⟩ := mem_sups.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨i,hi,j,hj,by simp [sup_eq_union]⟩
  rintro ⟨i,hi,j,hj,rfl⟩
  exact complete_mem hi hj

theorem rectangle_free (hd : Disjoint A B) : Loopless (rectangle A B) := by
  intro v h
  obtain ⟨i,hi,j,hj,hh⟩ := rectangle_mem.mp h
  have h₁ : i ∈ ({v} : Finset V) := by rw [hh]; simp
  have h₂ : j ∈ ({v} : Finset V) := by rw [hh]; simp
  have he := (mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm
  exact disjoint_left.mp hd hi (he.symm ▸ hj)

theorem rectangle_law (hd : Disjoint A B) (w : V → ℝ) (t : ℝ) :
    survive (rectangle A B) (A ∪ B) w t = kernel (t*vol w A) (t*vol w B) := by
  have h := occurs hd (sites_rank A) (sites_rank B) w t
  rw [all_single,all_single] at h
  unfold rectangle kernel vol
  linarith only [h]

theorem rectangle_cost (hw : ∀ i, 0 < w i) (hd : Disjoint A B) :
    Costly (rectangle A B) w (min (vol w A) 1 * min (vol w B) 1) := by
  have hp (X : Finset V) : 0 ≤ min (vol w X) 1 := le_min (vol_nn hw _) zero_le_one
  have hc (X : Finset V) := sites_cert (S:=X) hw (hp X) (min_le_right _ _) (min_le_left _ _)
  have hh := joined_cert hd (sites_rank A) (sites_rank B) hw (hc A) (hc B) (hp B)
  exact Precision.lower hw fun _ h => affordable (rectangle_rank hd) hh h

theorem point_rectangle (i j : V) :
    rectangle {i} {j} = ({{i,j}} : Graph V) := by
  ext E
  simp [rectangle_mem]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
