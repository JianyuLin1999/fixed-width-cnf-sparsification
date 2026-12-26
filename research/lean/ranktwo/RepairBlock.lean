import RepairPatch

/-!
# Greedy selection with a uniform charge per removed row
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem Pivot.patch_step (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i)
    (hf : Free H W) (hu : U ⊆ W) (hm : Cheap H W w U J) (hj : J < 1/100)
    (ha : 1/4 ≤ vol w (A ∩ U)) (hb : 6/25 ≤ vol w (B ∩ U)) :
    pending H W w L U - pending H W w L (U \ patch A B U) ≤
      stepCost L*(debt H W w U - debt H W w (U \ patch A B U)) := by
  have h₁ := p.patch_cost hw hf hu (show 1/5 ≤ vol w (A ∩ U) by linarith)
    (show 1/5 ≤ vol w (B ∩ U) by linarith)
  have h₂ := hm.captured hw (p.nonneg hw) (patch_sub A B U) (p.capture hw hj ha hb)
  have hc : 0 ≤ boundaryCost L := by linarith [boundary_pos p.large]
  rw [pending_change H w hu (patch_sub A B U)]
  calc
    _ ≤ boundaryCost L * (L+1) * J := by
      linarith only [h₁,mul_le_mul_of_nonneg_left (p.patch_cut hw hu) hc]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left h₂
        (mul_nonneg hc (show 0 ≤ L+1 by linarith [p.large]))
      unfold boundaryCost at h
      unfold stepCost boundaryCost
      linarith only [h]

theorem choose_block (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (hd : ∀ i ∈ W, deg H W w i ≤ L)
    (hf : Free H W) (hu : U ⊆ W) (hr : ∀ i ∈ U, 1/4 ≤ deg H U w i)
    (h : ¬ Cheap H W w U (1/100)) :
    ∃ D ⊆ U, D.Nonempty ∧ pending H W w L U - pending H W w L (U \ D) ≤
      stepCost L*(debt H W w U - debt H W w (U \ D)) := by
  obtain ⟨i,hi,j,hj,hf',hm⟩ := choose_pivot h
  have hj' := adj_sub H U i hj
  have p := pivot hw hl hd (hu hi) (hu hj')
  obtain ⟨ha,hb⟩ := part_floor hw hu hr hi hj' hf'
  refine ⟨_,patch_sub (adj H W i) (wing H W i j) U,?_,p.patch_step hw hf hu hm hf' ha hb⟩
  exact ⟨j,mem_union_left _ (by rwa [adj_part H hu])⟩

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
