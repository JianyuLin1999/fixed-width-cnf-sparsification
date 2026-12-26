import RepairPivot

/-!
# Charging lost block mass to holes and the old boundary
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem trim_cost (hw : ∀ i, 0 < w i) (H : Graph V) (ha : A ⊆ W)
    (hb : B ∩ U ⊆ D) (h : 1/5 ≤ vol w (B ∩ U)) :
    vol w A - vol w (A ∩ U) ≤ 5*(holes H w A B + links H w D (W \ U)) := by
  have ht : A \ (A ∩ U) ⊆ W \ U := by
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨ha hi,fun hu => hni (mem_inter.mpr ⟨hi,hu⟩)⟩
  have hq := holes_mono hw H (show A \ (A ∩ U) ⊆ A from sdiff_subset)
    (show B ∩ U ⊆ B from inter_subset_left)
  have he := links_mono hw H ht hb
  rw [links_symm H w (W \ U)] at he
  rw [holes] at hq
  linarith only [he,hq,mul_le_mul_of_nonneg_left h (vol_nn hw (A \ (A ∩ U))),
    vol_sub (show A ∩ U ⊆ A from inter_subset_left) w]

omit [DecidableEq V] in
theorem trim_abs (hw : ∀ i, 0 < w i) (ha : X ⊆ A) :
    |1-vol w X| ≤ |1-vol w A| + (vol w A - vol w X) := by
  have ht := abs_add_le (1-vol w A) (vol w A - vol w X)
  rw [abs_of_nonneg (sub_nonneg.mpr (vol_mono hw ha)),
    show 1-vol w A + (vol w A - vol w X) = 1-vol w X by ring] at ht
  exact ht

theorem Pivot.part_skew (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i)
    (ha : 1/5 ≤ vol w (A ∩ U)) (hb : 1/5 ≤ vol w (B ∩ U)) :
    skew (vol w (A ∩ U)) (vol w (B ∩ U)) ≤
      10*L*(J + links H w ((A ∩ U) ∪ (B ∩ U)) (W \ U)) := by
  have h₁ := trim_cost hw H (union_subset_iff.mp p.sub).1
    (show B ∩ U ⊆ (A ∩ U) ∪ (B ∩ U) from subset_union_right) hb
  have h₂ := trim_cost hw H (union_subset_iff.mp p.sub).2
    (show A ∩ U ⊆ (A ∩ U) ∪ (B ∩ U) from subset_union_left) ha
  rw [holes_symm H w B A] at h₂
  have hx : A ∩ U ⊆ A := inter_subset_left
  have hy : B ∩ U ⊆ B := inter_subset_left
  apply (skew_cap (vol_nn hw _) (vol_nn hw _)
    ((vol_mono hw hx).trans p.left) ((vol_mono hw hy).trans p.right)).2.trans
  rw [mul_comm 10 L,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [trim_abs hw hx,trim_abs hw hy,h₁,h₂,p.prices hw,
      abs_nonneg (1-vol w A),abs_nonneg (1-vol w B)]) (by linarith only [p.large])

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
