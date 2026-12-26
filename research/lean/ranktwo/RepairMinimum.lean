import RepairMenu

/-!
# The edit cost is a minimum, even with arbitrary real weights
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem attained (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    Layout H w W (rho H w W) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    let F := (menu H w W).filter (Layout H w W)
    obtain ⟨c,hc,pc,_⟩ := candidate hw (Layout.all H w W) ih Subset.rfl
    obtain ⟨m,hm,hmin⟩ := exists_min_image F id ⟨c,mem_filter.mpr ⟨hc,pc⟩⟩
    have pm : Layout H w W m := (mem_filter.mp hm).2
    have hl : m ≤ rho H w W := by
      refine rho_ge fun e p => ?_
      obtain ⟨x,hx,px,he⟩ := candidate hw p ih Subset.rfl
      exact (hmin _ (mem_filter.mpr ⟨hx,px⟩)).trans he
    rw [le_antisymm (pm.bound hw) hl]
    exact pm

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
