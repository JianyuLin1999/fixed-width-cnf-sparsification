import SharpMass
import TreeGlue
import MinEdges

/-! A subtree returns a plan together with a set of keys, a validity proof
for the keys, and a uniform bound at every leaf. We retain singleton edges
in the remainder, which is sufficient for the signed CNF application. -/
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Containers
variable {V : Type*} [Fintype V] [DecidableEq V]
  {r : ℕ} {q β : ℝ} {B : Graph V} {S : Finset V}

structure Subtree (r : ℕ) (q β : ℝ) (B : Graph V) (S : Finset V) where
  plan : Plan V
  keys : Graph V
  tree : Tree plan B S keys
  valid : ∀ T ∈ keys, S ⊆ T ∧ Legal B T
  full : ∀ T ∈ keys, plan.container T = univ
  data : ∀ T ∈ keys, (T.card : ℝ) ≤ 256*q*Fintype.card V/β ∧
    (∀ F ∈ plan.remainder T, F.card ≤ r) ∧
    Certificate (plan.remainder T) T (128*q) β

omit [Fintype V] in
theorem legal_of_trim (Y : Finset V) (h : Legal (trim B) Y) : Legal B Y := by
  intro E he heY
  obtain ⟨F,hF,hFE⟩ := trim_cover B E he
  exact h F hF (hFE.trans heY)

def Subtree.untrim (a : Subtree r q β (trim B) S) : Subtree r q β B S where
  plan := a.plan
  keys := a.keys
  tree := Tree.prune (trim_subset B) (trim_cover B) a.tree
  valid T ht := ⟨(a.valid T ht).1, legal_of_trim T (a.valid T ht).2⟩
  full := a.full
  data := a.data

theorem join_subtrees (U : Finset V)
    (yes : Subtree r q β (B.image fun E => E \ U) (S ∪ U))
    (no : Subtree r q β (insert U B) S) : Nonempty (Subtree r q β B S) := by
  have yesOK (T : Finset V) (h : T ∈ yes.keys) : S ⊆ T ∧ U ⊆ T ∧ Legal B T := by
    obtain ⟨hc,hl⟩ := yes.valid T h
    obtain ⟨hs,hu⟩ := union_subset_iff.mp hc
    exact ⟨hs,hu,(legal_erase B hu).mp hl⟩
  have noOK (T : Finset V) (h : T ∈ no.keys) : S ⊆ T ∧ ¬ U ⊆ T ∧ Legal B T := by
    obtain ⟨hc,hl⟩ := no.valid T h
    exact ⟨hc,(legal_insert B U T).mp hl⟩
  have disj : Disjoint yes.keys no.keys :=
    disjoint_left.mpr fun T ht hn => (noOK T hn).2.1 (yesOK T ht).2.1
  refine ⟨⟨mergePlan yes.keys yes.plan no.plan, yes.keys ∪ no.keys,
    mergeTree U yes.tree no.tree disj, ?_, ?_, ?_⟩⟩
  · intro T ht
    rcases mem_union.mp ht with h | h
    · exact ⟨(yesOK T h).1,(yesOK T h).2.2⟩
    · exact ⟨(noOK T h).1,(noOK T h).2.2⟩
  · intro T ht
    rcases mem_union.mp ht with h | h
    · exact (merge_yes yes.plan no.plan h).1.trans (yes.full T h)
    · have hn : T ∉ yes.keys := fun hy => disjoint_left.mp disj hy h
      exact (merge_no yes.plan no.plan hn).1.trans (no.full T h)
  · intro T ht
    rcases mem_union.mp ht with h | h
    · rw [(merge_yes yes.plan no.plan h).2]
      exact yes.data T h
    · have hn : T ∉ yes.keys := fun hy => disjoint_left.mp disj hy h
      rw [(merge_no yes.plan no.plan hn).2]
      exact no.data T h

omit [Fintype V] in
lemma fresh_yes (fresh : ∀ E ∈ B, Disjoint S E) (U : Finset V) :
    ∀ E ∈ trim (B.image fun F => F \ U), Disjoint (S ∪ U) E := by
  intro E he
  obtain ⟨F,hF,rfl⟩ := mem_image.mp (trim_subset _ he)
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨hf,hu⟩ := mem_sdiff.mp hx'
  exact (mem_union.mp hx).elim (fun h => disjoint_left.mp (fresh F hF) h hf) hu

omit [Fintype V] in
lemma fresh_no (fresh : ∀ E ∈ B, Disjoint S E) {E U : Finset V}
    (he : E ∈ B) (hs : U ⊂ E) : ∀ F ∈ trim (insert U B), Disjoint S F := by
  intro F hf
  rcases mem_insert.mp (trim_subset _ hf) with rfl | h
  · exact (fresh _ he).mono_right hs.1
  · exact fresh _ h

end Flagship.Containers
