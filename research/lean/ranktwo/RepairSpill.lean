import RepairProject
import RepairHoles

/-!
# Incident edge weight left after keeping the cross edges
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

def spill (H : Graph V) (w : V → ℝ) (W A B : Finset V) :=
  links H w A (W \ B) + links H w B (W \ A)

theorem spill_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W A B : Finset V) :
    0 ≤ spill H w W A B := add_nonneg (links_nn hw _ _ _) (links_nn hw _ _ _)

theorem spill_eq (H : Graph V) (w : V → ℝ) (hd : Disjoint A B) (hs : A ∪ B ⊆ W) :
    spill H w W A B = links H w (A ∪ B) W - 2*links H w A B := by
  have ha := links_sub_right (union_subset_iff.mp hs).1 H w B
  have hb := links_sub_right (union_subset_iff.mp hs).2 H w A
  rw [links_symm H w B A] at ha
  rw [spill,links_add hd]
  linarith only [ha,hb]

theorem spill_cut (H : Graph V) (w : V → ℝ) (hd : Disjoint A B) (hs : A ∪ B ⊆ W) :
    spill H w W A B = links H w A A + links H w B B + links H w (A ∪ B) (W \ (A ∪ B)) := by
  rw [spill_eq H w hd hs,←links_sub_right hs H w (A ∪ B),links_union hd]
  ring

theorem cut_le (hw : ∀ i, 0 < w i) (H : Graph V) (hd : Disjoint A B) (hs : A ∪ B ⊆ W) :
    links H w (A ∪ B) (W \ (A ∪ B)) ≤ spill H w W A B := by
  rw [spill_cut H w hd hs]
  exact le_add_of_nonneg_left (add_nonneg (links_nn hw _ _ _) (links_nn hw _ _ _))

theorem spill_part (hw : ∀ i, 0 < w i) (H : Graph V) (hu : U ⊆ W) (A B : Finset V) :
    spill H w U (A ∩ U) (B ∩ U) ≤ spill H w W A B := by
  have aux (X : Finset V) : U \ (X ∩ U) ⊆ W \ X := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hu hi,fun hx => h (mem_inter.mpr ⟨hx,hi⟩)⟩
  exact add_le_add (links_mono hw H inter_subset_left (aux B))
    (links_mono hw H inter_subset_left (aux A))

theorem install (hw : ∀ i, 0 < w i) (hf : Free H W) (hd : Disjoint A B) (hs : A ∪ B ⊆ W) :
    rho H w W - rho H w (W \ (A ∪ B)) ≤
      2*spill H w W A B + 2*holes H w A B + skew (vol w A) (vol w B) := by
  have hb := (Layout.block (w:=w) A B hd (hf.sub hs)).bound hw
  rw [spill_cut H w hd hs,holes]
  unfold offer at hb
  linarith only [rho_join hw H hs,hb,links_nn hw H A A,links_nn hw H B B]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
