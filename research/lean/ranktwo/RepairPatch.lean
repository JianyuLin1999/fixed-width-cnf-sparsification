import RepairBoundary
import RepairMissing
import RepairChoose

/-!
# Installing an induced block and paying its boundary
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def patch (A B U : Finset V) := (A ∩ U) ∪ (B ∩ U)

theorem patch_sub (A B U : Finset V) : patch A B U ⊆ U :=
  union_subset inter_subset_right inter_subset_right

theorem Pivot.capture (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i)
    (hj : J < 1/100) (ha : 1/4 ≤ vol w (A ∩ U)) (hb : 6/25 ≤ vol w (B ∩ U)) :
    1/20 ≤ links H w (patch A B U) U := by
  apply le_trans _ (links_mono hw H (show A ∩ U ⊆ patch A B U from subset_union_left)
    (show B ∩ U ⊆ U from inter_subset_right))
  have hh := (holes_mono hw H (show A ∩ U ⊆ A from inter_subset_left)
    (show B ∩ U ⊆ B from inter_subset_left)).trans (p.holes_le hw)
  unfold holes at hh
  linarith only [hh,hj,mul_le_mul ha hb (by norm_num) (vol_nn hw (A ∩ U))]

theorem Pivot.patch_cut (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i) (hu : U ⊆ W) :
    links H w (patch A B U) (U \ patch A B U) ≤ L*J :=
  (cut_le hw H (p.disj.mono inter_subset_left inter_subset_left) (patch_sub A B U)).trans
    ((spill_part hw H hu A B).trans (p.spill_le hw))

theorem Pivot.patch_cost (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i)
    (hf : Free H W) (hu : U ⊆ W) (ha : 1/5 ≤ vol w (A ∩ U)) (hb : 1/5 ≤ vol w (B ∩ U)) :
    rho H w U - rho H w (U \ patch A B U) ≤
    boundaryCost L*(J + links H w (patch A B U) (W \ U)) := by
  have hd : Disjoint (A ∩ U) (B ∩ U) := p.disj.mono inter_subset_left inter_subset_left
  have hx := (spill_part hw H hu A B).trans (p.spill_le hw)
  have hq := (holes_mono hw H (show A ∩ U ⊆ A from inter_subset_left)
    (show B ∩ U ⊆ B from inter_subset_left)).trans (p.holes_le hw)
  have ht := mul_nonneg (show 0 ≤ L by linarith [p.large])
    (links_nn hw H ((A ∩ U) ∪ (B ∩ U)) (W \ U))
  unfold boundaryCost patch
  linarith only [install hw (hf.sub hu) hd (patch_sub A B U),hx,hq,p.part_skew hw ha hb,
    ht,p.nonneg hw,mul_le_mul_of_nonneg_right p.large (p.nonneg hw)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
