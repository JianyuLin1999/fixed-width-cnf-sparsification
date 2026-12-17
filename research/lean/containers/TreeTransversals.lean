import TreeRouting

/-!
# Complete multipartite hypergraphs are read-once at their true rank
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem all_missing (hu : U.Nonempty) :
    ReadTree (fun X => ∀ v ∈ U, v ∉ X) U 1 := by
  induction hu using Finset.Nonempty.cons_induction with
  | singleton v => simpa using ReadTree.leaf v
  | cons v U hv _ ih =>
    rw [cons_eq_insert]
    have ht := ReadTree.both (ReadTree.leaf v) ih (disjoint_singleton_left.mpr hv)
    simpa using ht

theorem empty_row (hm : 0 < m) (v : V) :
    ReadTree (fun X : Finset (V × Fin m) => v ∉ downstairs X) ({v} ×ˢ univ) 1 := by
  have h₀ : (({v} : Finset V) ×ˢ (univ : Finset (Fin m))).Nonempty :=
    ⟨(v,⟨0,hm⟩),by simp⟩
  have he : (fun X : Finset (V × Fin m) => v ∉ downstairs X) =
      (fun X => ∀ z ∈ ({v} : Finset V) ×ˢ (univ : Finset (Fin m)), z ∉ X) := by
    funext X
    apply propext
    simp [downstairs]
  rw [he]
  exact all_missing h₀

theorem missing_row (hm : 0 < m) (hw : W.Nonempty) :
    ReadTree (fun X : Finset (V × Fin m) => ¬ W ⊆ downstairs X)
      (W ×ˢ univ) W.card := by
  induction hw using Finset.Nonempty.cons_induction with
  | singleton v => simpa using empty_row hm v
  | cons v W hv _ ih =>
    rw [cons_eq_insert]
    have hd : Disjoint (({v} : Finset V) ×ˢ (univ : Finset (Fin m))) (W ×ˢ univ) := by
      rw [disjoint_left]
      rintro ⟨w,i⟩
      simp
      exact fun h => h.symm ▸ hv
    have he : (fun X : Finset (V × Fin m) => ¬ insert v W ⊆ downstairs X) =
        (fun X => v ∉ downstairs X ∨ ¬ W ⊆ downstairs X) := by
      funext X
      exact propext (by rw [insert_subset_iff]; tauto)
    have hu : insert v W ×ˢ (univ : Finset (Fin m)) = ({v} ×ˢ univ) ∪ (W ×ˢ univ) := by
      ext ⟨w,i⟩
      simp [eq_comm]
    rw [he,hu,card_insert_of_notMem hv,add_comm]
    exact ReadTree.any (empty_row hm v) ih hd

theorem transversal_tree [Fintype V] (hm : 0 < m) (hw : W.Nonempty) :
    TreeModel (blow {W} m) (W ×ˢ univ) W.card := by
  refine ⟨_,_,_,missing_row hm hw,le_rfl,?_⟩
  intro X _
  rw [blow_legal _ hm]
  simp [Legal]



end
end Flagship.Containers.Routing
