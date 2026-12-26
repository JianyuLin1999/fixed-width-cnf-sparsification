import RepairLocal

/-!
# An induction potential with credit for edges leaving the active set
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def boundaryCost (L : ℝ) := 16*L

def stepCost (L : ℝ) := 320*L*(L+1)

def pending (H : Graph V) (W : Finset V) (w : V → ℝ) (L : ℝ) (U : Finset V) :=
  rho H w U - boundaryCost L * links H w U (W \ U)

theorem boundary_pos (hl : 2 ≤ L) : 2 ≤ boundaryCost L := by
  unfold boundaryCost
  linarith

theorem step_large (hl : 2 ≤ L) : 100 ≤ stepCost L ∧ 8+8*boundaryCost L ≤ stepCost L := by
  unfold boundaryCost stepCost
  constructor <;> nlinarith

theorem pending_le (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (H : Graph V) (W U : Finset V) :
    pending H W w L U ≤ rho H w U :=
  sub_le_self _ (mul_nonneg (by linarith [boundary_pos hl]) (links_nn hw _ _ _))

theorem boundary_change (H : Graph V) (w : V → ℝ) (hu : U ⊆ W) (hs : D ⊆ U) :
    links H w (U \ D) (W \ (U \ D)) - links H w U (W \ U) =
      links H w D (U \ D) - links H w D (W \ U) := by
  have h : W \ (U \ D) = D ∪ (W \ U) := by
    ext i
    have h₁ : i ∈ D → i ∈ U := @hs i
    have h₂ : i ∈ U → i ∈ W := @hu i
    simp only [mem_sdiff,mem_union]
    tauto
  have hd : Disjoint D (W \ U) :=
    disjoint_left.mpr fun _ hd hi => (mem_sdiff.mp hi).2 (hs hd)
  rw [h,links_add_right hd,links_symm H w (U \ D) D]
  linarith only [links_sub hs H w (W \ U)]

theorem pending_change (H : Graph V) (w : V → ℝ) (hu : U ⊆ W) (hs : D ⊆ U) (L : ℝ) :
    pending H W w L U - pending H W w L (U \ D) =
      rho H w U - rho H w (U \ D) + boundaryCost L *
        (links H w D (U \ D) - links H w D (W \ U)) := by
  rw [←boundary_change H w hu hs,pending,pending]
  ring

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
