import RepairLight
import RepairBlock
import RepairDrops

/-!
# Global repair by induction with an ambient potential
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem greedy (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (hd : ∀ i ∈ W, deg H W w i ≤ L)
    (hf : Free H W) {U : Finset V} (hu : U ⊆ W) :
    pending H W w L U ≤ stepCost L*(bias H W w U + debt H W w U) := by
  have hp : 0 ≤ stepCost L := by linarith [(step_large hl).1]
  by_cases h : Cheap H W w U (1/100)
  · apply (pending_le hw hl H W U).trans
    apply ((Layout.clear _ (hf.sub hu) (w:=w)).bound hw).trans
    apply (h.clear hw).trans
    exact mul_le_mul (step_large hl).1 (le_add_of_nonneg_left (bias_nn hw _ _ _))
      (debt_nn hw _ _ _) hp
  by_cases hr : ∀ i ∈ U, 1/4 ≤ deg H U w i
  · obtain ⟨D,hs,hn,hb⟩ := choose_block hw hl hd hf hu hr h
    have ht : #(U \ D) < #U := by
      rw [card_sdiff_of_subset hs]
      have := hn.card_pos
      have := card_le_card hs
      omega
    have hi := greedy hw hl hd hf (Subset.trans (show U \ D ⊆ U from sdiff_subset) hu)
    linarith only [hb,hi,mul_le_mul_of_nonneg_left (bias_le hw H W
      (show U \ D ⊆ U from sdiff_subset)) hp]
  push Not at hr
  obtain ⟨i,hi,hi'⟩ := hr
  have hs : ({i} : Finset V) ⊆ U := singleton_subset_iff.mpr hi
  have ht : #(U \ {i}) < #U := by
    have hn := card_le_card hs
    rw [card_sdiff_of_subset hs,card_singleton]
    rw [card_singleton] at hn
    omega
  have ih := greedy hw hl hd hf (Subset.trans (show U \ {i} ⊆ U from sdiff_subset) hu)
  linarith only [light_step hw hl hf hu hi hi'.le,ih,
    mul_le_mul_of_nonneg_left (debt_sub hw H W hs) hp]
termination_by #U

def repairRate (L : ℝ) := stepCost L*(2*L+3)

theorem global_cost (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (hd : ∀ i ∈ W, deg H W w i ≤ L)
    (hf : Free H W) :
    rho H w W ≤ repairRate L * defects H W w := by
  have h := greedy hw hl hd hf (Subset.rfl : W ⊆ W)
  rw [pending,links_symm H w W,show W \ W = ∅ by simp,links_empty,mul_zero,sub_zero] at h
  refine h.trans ?_
  rw [repairRate,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [bias_cap hw H W,debt_cap hw hl hd])
    (by linarith [(step_large hl).1])

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
