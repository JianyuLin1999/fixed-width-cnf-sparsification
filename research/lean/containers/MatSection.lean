import MatTree

/-!
# Fixing an accepted set and contracting the forced child flags
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

theorem MatTree.adjoin (h : MatTree P U) (hs : P S) :
    MatTree (fun X => P (S ∪ X)) U := by
  induction h with
  | leaf v =>
    have he : (fun X => v ∉ S ∪ X) = fun X => v ∉ X := by
      funext X
      simp [hs]
    rw [he]
    exact MatTree.leaf v
  | @gate D σ L Q P U hm hd hu hc he ih =>
    let B := flags D Q S
    have hb : B ⊆ D := flag_subset _ _ _
    have hh : σ B := (he S).mp hs
    refine MatTree.gate (L:=L) (Q:=fun i X => Q i (S ∪ X)) (hm.shrink hb hh)
      (fun _ h₁ _ h₂ => hd (sdiff_subset h₁) (sdiff_subset h₂))
      ((biUnion_subset_iff_forall_subset.mpr fun i hi =>
        biUnion_subset_iff_forall_subset.mp hu i (sdiff_subset hi))) ?_ ?_
    · intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact ih i hi (by_contradiction fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    intro X
    have eq : flags D Q (S ∪ X) = B ∪ flags (D \ B) (fun i X => Q i (S ∪ X)) X := by
      ext i
      by_cases h : i ∈ B
      · have hh := mem_filter.mp h
        exact iff_of_true (mem_filter.mpr ⟨hh.1,fun h => hh.2
          ((hc i hh.1).down subset_union_left h)⟩) (mem_union_left _ h)
      simp only [mem_union,h,false_or,flags,mem_filter,mem_sdiff,not_false_eq_true,and_true]
    simp only [he,circuitGate,eq]

/-- The formula is needed only on the ambient cube of the hypergraph. -/
def MatModel (H : Graph V) (W : Finset V) :=
  ∃ (P : Finset V → Prop) (U : Finset V), MatTree P U ∧
    ∀ X ⊆ W, Legal H X ↔ P X

theorem MatModel.branch (h : MatModel H U) (hs : S ⊆ U) (hw : W ⊆ U)
    (hl : Legal H S) : MatModel (residual H S W) W := by
  obtain ⟨P,T,ht,he⟩ := h
  refine ⟨_,T,ht.adjoin ((he S hs).mp hl),?_⟩
  intro X hx
  rw [residual_legal hx]
  exact he _ (union_subset hs (hx.trans hw))


end
end Flagship.Containers.Routing
