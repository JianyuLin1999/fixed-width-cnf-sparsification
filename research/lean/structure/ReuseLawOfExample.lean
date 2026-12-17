import ReuseHierarchy
import TreeFailure

/-!
# Probabilities on disjoint groups of rows
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

theorem missing_all (hw : E ⊆ W) (ht : 0 ≤ t) (he : E.Nonempty) :
    accept W t (fun X => ¬E ⊆ X) = Real.exp (-rateCurve E.card t) := by
  have hu := sure_edge hw t
  rw [hit] at hu
  rw [rateCurve,neg_neg,Real.exp_log (sub_pos.mpr
    (pow_lt_one₀ (chance_nn ht) (chance_top t) (card_pos.mpr he).ne'))]
  have h : testFn (fun X => ¬ E ⊆ X) = okay {E} := by
    funext X
    simp [testFn,okay,Legal]
  rw [accept,h]
  linarith

omit [DecidableEq R] in
theorem outside (f : R → Finset V) (I : Finset R) :
    Off (I.biUnion f) (fun X => ∀ i ∈ I, ¬ f i ⊆ X) := by
  intro v hv X
  apply propext
  refine ⟨fun h i hi e => h i hi (e.trans (subset_insert _ _)),?_⟩
  intro h i hi e
  apply h i hi
  intro w hw
  exact (mem_insert.mp (e hw)).resolve_left (fun a =>
    hv (mem_biUnion.mpr ⟨i,hi,a ▸ hw⟩))

theorem rows_probability (f : R → Finset V)
    (hw : ∀ i, f i ⊆ W) (hcard : ∀ i, (f i).card = k) (hk : 0 < k)
    (hf : ∀ i j, i ≠ j → Disjoint (f i) (f j)) (ht : 0 ≤ t) (I : Finset R) :
    accept W t (fun X => ∀ i ∈ I, ¬ f i ⊆ X) = Real.exp (-(I.card*rateCurve k t)) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [accept_eq (z:=1) (fun X _ => by simp [testFn])]
    simp
  | @insert i I hi ih =>
    have hd : Disjoint (f i) (I.biUnion f) := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨j,hj,he⟩ := mem_biUnion.mp hw'
      exact disjoint_left.mp (hf i j (fun e => hi (e ▸ hj))) hw he
    have ho : Off (f i) (fun X => ¬ f i ⊆ X) := by
      simpa using (outside f {i})
    have he : (fun X => ∀ j ∈ insert i I, ¬ f j ⊆ X) =
        (fun X => ¬ f i ⊆ X ∧ ∀ j ∈ I, ¬ f j ⊆ X) := by ext; simp
    rw [he,off_mul hd ho (outside f I),ih,missing_all (hw i) ht
      (card_pos.mp ((hcard i).symm ▸ hk)),hcard,← Real.exp_add,card_insert_of_notMem hi]
    push_cast
    congr 1
    ring

end
end Flagship.Containers.Routing.Reused.Hierarchy
