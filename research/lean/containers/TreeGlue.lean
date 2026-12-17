import Containers

/-! # Gluing decision trees over disjoint sets of leaf keys -/

namespace Flagship.Containers
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {R R' : Plan V} {B K L : Graph V} {S T : Finset V}

/-- A terminal plan retaining every edge, including all singleton edges. -/
def leafPlan (B : Graph V) : Plan V where
  container _ := univ
  remainder _ := B

omit [DecidableEq V] in
@[simp] theorem leafPlan_container (B : Graph V) (S : Finset V) :
    (leafPlan B).container S = univ := rfl

omit [DecidableEq V] in
@[simp] theorem leafPlan_remainder (B : Graph V) (S : Finset V) :
    (leafPlan B).remainder S = B := rfl

theorem leafTree (B : Graph V) (S : Finset V) : Tree (leafPlan B) B S {S} := by
  simpa [units] using Tree.leaf (R := leafPlan B) S

/-- Changing the plan outside the leaf keys preserves the whole tree. -/
theorem Tree.replace (tree : Tree R B S K)
    (agree : ∀ T ∈ K, R'.container T = R.container T ∧ R'.remainder T = R.remainder T) :
    Tree R' B S K := by
  induction tree with
  | leaf S =>
    obtain ⟨hc, hr⟩ := agree S (mem_singleton_self _)
    rw [← hc, ← hr]
    exact Tree.leaf S
  | prune sub cover _ ih =>
    exact Tree.prune sub cover (ih agree)
  | ask U _ _ ihY ihN =>
    exact Tree.ask U
      (ihY fun T ht => agree T (mem_union_left _ ht))
      (ihN fun T ht => agree T (mem_union_right _ ht))

def mergePlan (K : Graph V) (R R' : Plan V) : Plan V where
  container T := if T ∈ K then R.container T else R'.container T
  remainder T := if T ∈ K then R.remainder T else R'.remainder T

omit [Fintype V] in
theorem merge_yes (R R' : Plan V) (ht : T ∈ K) :
    (mergePlan K R R').container T = R.container T ∧
      (mergePlan K R R').remainder T = R.remainder T :=
  ⟨if_pos ht, if_pos ht⟩

omit [Fintype V] in
theorem merge_no (R R' : Plan V) (ht : T ∉ K) :
    (mergePlan K R R').container T = R'.container T ∧
      (mergePlan K R R').remainder T = R'.remainder T :=
  ⟨if_neg ht, if_neg ht⟩

theorem mergeTree (U : Finset V) (yes : Tree R (B.image fun E => E \ U) (S ∪ U) K)
    (no : Tree R' (insert U B) S L) (disj : Disjoint K L) :
    Tree (mergePlan K R R') B S (K ∪ L) :=
  Tree.ask U (yes.replace fun _ ht => merge_yes R R' ht)
    (no.replace fun _ ht => merge_no R R' (fun hy => disjoint_left.mp disj hy ht))

end
end Flagship.Containers
