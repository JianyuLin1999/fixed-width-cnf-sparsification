import LiveRemainders

/-!
# Recover a switched set using any one of its vertices
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


/-- A fixed edge of the induced family at a marked vertex. -/
def readEdge (H : Graph V) (Y : Finset V) (v : V) : Finset V :=
  if h : ∃ E ∈ H, v ∈ E ∧ E ⊆ Y then h.choose else ∅

theorem read_size (hr : ∀ E ∈ H, E.card ≤ r) (Y : Finset V) (v : V) :
    (readEdge H Y v).card ≤ r := by
  unfold readEdge
  split
  · rename_i h; exact hr _ h.choose_spec.1
  · simp

theorem decode (hf : F ∈ live H X) {v : V} (hv : v ∈ F) :
    F ⊆ readEdge H (X ∪ F) v := by
  obtain ⟨A,ha,hax⟩ := (lives hf).1
  have hex : ∃ E ∈ H, v ∈ E ∧ E ⊆ X ∪ F := by
    refine ⟨A, ha, ?_, ?_⟩
    · rw [← hax] at hv
      exact (mem_sdiff.mp hv).1
    · rw [← hax,union_sdiff_self_eq_union]
      exact subset_union_right
  rw [readEdge, dif_pos hex]
  obtain ⟨he,hve,hs⟩ := hex.choose_spec
  have ht : hex.choose \ X ∈ tails H X :=
    is_tail.mpr ⟨⟨_, he, rfl⟩, v, mem_sdiff.mpr
      ⟨hve, disjoint_left.mp (apart hf).symm hv⟩⟩
  have hsub : hex.choose \ X ⊆ F := by
    intro u hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    exact (mem_union.mp (hs hu)).resolve_left hn
  have hh := (mem_filter.mp hf).2 _ ht hsub
  exact (Finset.Subset.refl _ |>.trans (Finset.subset_of_eq hh.symm)).trans sdiff_subset

/-- All possible residues at a switched configuration. -/
def menu (H : Graph V) (Y : Finset V) : Graph V :=
  Y.biUnion fun v => (readEdge H Y v).powerset

theorem menu_size (hr : ∀ E ∈ H, E.card ≤ r) (Y : Finset V) :
    (menu H Y).card ≤ Y.card * 2^r := by
  calc
    _ ≤ ∑ v ∈ Y, (readEdge H Y v).powerset.card := card_biUnion_le
    _ ≤ ∑ _v ∈ Y, 2^r := by
      refine sum_le_sum fun v _ => ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (read_size hr Y v)
    _ = _ := by simp

theorem in_menu (hf : F ∈ live H X) : F ∈ menu H (X ∪ F) := by
  obtain ⟨v,hv⟩ := (lives hf).2
  exact mem_biUnion.mpr ⟨v, mem_union_right _ hv, mem_powerset.mpr (decode hf hv)⟩

end
end Flagship.Containers.Fragments
