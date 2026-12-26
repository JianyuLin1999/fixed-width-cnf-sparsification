import RepairPivot
import RepairInduced

/-!
# A local bound for deleting one neighbourhood
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem volume_error (hw : ∀ i, 0 < w i) (H : Graph V) (W A : Finset V) :
    links H w A W ≤ vol w A + excess H W w A := by
  rw [vol,excess,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (1-deg H W w i)) (hw i).le]

theorem Pivot.spill_le (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i) :
    spill H w W A B ≤ L*J := by
  have hl : 0 ≤ L := by linarith only [p.large]
  obtain ⟨h₁,h₂⟩ := skew_cap (vol_nn hw _) (vol_nn hw _) p.left p.right
  have hv := mul_le_mul_of_nonneg_left p.bill hl
  have hq := mul_le_mul_of_nonneg_right p.large (holes_nn hw H A B)
  have he := mul_le_mul_of_nonneg_right (show 1 ≤ L by linarith only [p.large])
    (add_nonneg (excess_nn hw H W A) (excess_nn hw H W B))
  rw [spill_eq H w p.disj p.sub,links_add p.disj]
  unfold holes at hv hq
  linarith only [hv,hq,he,h₁,h₂,volume_error hw H W A,volume_error hw H W B]

theorem remove_links (hw : ∀ i, 0 < w i) (H : Graph V) (hd : Disjoint A B)
    (hs : A ∪ B ⊆ W) :
    links H w (W \ A) (W \ A) - links H w (W \ (A ∪ B)) (W \ (A ∪ B)) ≤
      2 * spill H w W A B := by
  have hb : B ⊆ W \ A := fun _ hi =>
    mem_sdiff.mpr ⟨hs (mem_union_right A hi),disjoint_left.mp hd.symm hi⟩
  have he : (W \ A) \ B = W \ (A ∪ B) := by
    ext i
    simp only [mem_sdiff,mem_union]
    tauto
  rw [←he,links_off hb H w,spill]
  linarith only [links_sub_right hb H w B,links_nn hw H B B,links_nn hw H A (W \ B)]

theorem Pivot.drop_le (p : Pivot H w W A B L J) (hw : ∀ i, 0 < w i) (hf : Free H W) :
    drop H w W A ≤ 6*L*J := by
  have hp := p.nonneg hw
  have hl := p.large
  have hs : W \ (A ∪ B) ⊆ W \ A := sdiff_subset_sdiff Subset.rfl subset_union_left
  apply max_le
  · linarith only [install hw hf p.disj p.sub,rho_restrict hw H hs,
      remove_links hw H p.disj p.sub,p.spill_le hw,p.holes_le hw,p.skew_le hw,
      mul_le_mul_of_nonneg_right hl hp]
  exact mul_nonneg (by linarith) hp

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
