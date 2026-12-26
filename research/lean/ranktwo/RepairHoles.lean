import RepairCuts

/-!
# Induced neighbours, overlaps and missing cross edges
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

theorem adj_part (H : Graph V) (hu : U ⊆ W) (i : V) :
    adj H W i ∩ U = adj H U i := by
  ext j
  simp only [mem_inter,adj_mem]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu h.1,h.2⟩,h.1⟩⟩

theorem common_vol (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :
    common H W w i j = vol w (adj H W j ∩ adj H W i) := by
  rw [adj_part H (adj_sub H W i)]
  simp [common,vol,adj,sum_filter]

def holes (H : Graph V) (w : V → ℝ) (A B : Finset V) :=
  vol w A * vol w B - links H w A B

theorem holes_nn (hw : ∀ i, 0 < w i) (H : Graph V) (A B : Finset V) :
    0 ≤ holes H w A B := sub_nonneg.mpr (links_cap hw _ _ _)

theorem holes_symm (H : Graph V) (w : V → ℝ) (A B : Finset V) :
    holes H w A B = holes H w B A := by rw [holes,holes,mul_comm,links_symm]

theorem holes_sub (H : Graph V) (w : V → ℝ) (ha : X ⊆ A) (B : Finset V) :
    holes H w (A \ X) B + holes H w X B = holes H w A B := by
  unfold holes
  rw [←vol_sub ha,add_mul,←links_sub ha H w B]
  ring

theorem holes_le (hw : ∀ i, 0 < w i) (H : Graph V) (ha : X ⊆ A) (B : Finset V) :
    holes H w X B ≤ holes H w A B := by
  rw [←holes_sub H w ha B]
  exact le_add_of_nonneg_left (holes_nn hw _ _ _)

theorem holes_mono (hw : ∀ i, 0 < w i) (H : Graph V) (ha : X ⊆ A) (hb : Y ⊆ B) :
    holes H w X Y ≤ holes H w A B := by
  refine (holes_le hw H ha Y).trans ?_
  rw [holes_symm,holes_symm H w A B]
  exact holes_le hw H hb A

theorem paths_holes (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :
    openPaths H W w i j = holes H w (adj H W i) (adj H W j) := by
  have hh : closed H W w i j = links H w (adj H W i) (adj H W j) := by
    simp only [closed,links,crossCost,deg,adj,sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  change _ = deg H W w i * deg H W w j - _
  rw [←path_total,hh,add_sub_cancel_left]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
