import TreeAssembly
import Bernoulli

/-!
# Building the decision tree

The signed application needs only a bound in terms of the ambient vertex
count. Unnormalized partition functions are at least one, because the empty
independent set has weight one. This gives a short proof of the requisite
fingerprint budget with no relative entropy inequality.
-/
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Containers
variable {V : Type*} [Fintype V] [DecidableEq V] {q p β : ℝ}
    {r : ℕ} {B : Graph V} {S : Finset V}

lemma yes_budget (hp : 0 < p) (hp' : p < 1/2) (hb : 0 < β)
    (hB : ∅ ∉ B) (initial : Budget p β B S)
    (U : Finset V) (bad : β * U.card < deficit B (mu p B) U) :
    Budget p β (trim (B.image fun F => F \ U)) (S ∪ U) := by
  unfold Budget at *
  apply (Z_mono hp hp' (fun Y => legal_of_trim Y)).trans
  rw [Z_shift hp hp' hB U]
  have hZ := Z_one_le hp hp' hB
  calc
    _ ≤ Z p B * Real.exp (-(β*U.card)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith [Real.add_one_le_exp (-(β*U.card))]
    _ ≤ Real.exp (cost p*Fintype.card V - β*S.card) * Real.exp (-(β*U.card)) :=
      mul_le_mul_of_nonneg_right initial (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp]
      have h : ((S ∪ U).card : ℝ) ≤ S.card + (U.card:ℝ) := by
        exact_mod_cast card_union_le S U
      linarith [mul_le_mul_of_nonneg_left h hb.le]

lemma no_budget (hp : 0 < p) (hp' : p < 1/2)
    (initial : Budget p β B S) (U : Finset V) :
    Budget p β (trim (insert U B)) S := by
  apply le_trans _ initial
  apply Z_mono hp hp'
  intro Y hY
  exact ((legal_insert B U Y).mp (legal_of_trim Y hY)).2

omit [DecidableEq V] in
lemma key_size (hq : 0 < q) (hq' : q < 1/256) (hb : 0 < β)
    (hB : ∅ ∉ B) (initial : Budget (128*q) β B S) :
    (S.card:ℝ) ≤ 256*q*Fintype.card V/β := by
  have h := (Z_one_le (by positivity : 0 < 128*q) (by linarith) hB).trans initial
  rw [Real.one_le_exp_iff] at h
  rw [le_div_iff₀ hb]
  linarith [mul_le_mul_of_nonneg_right (cost_le (by positivity : 0 < 128*q) (by linarith)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

lemma build_subtree (hq : 0 < q) (hq' : q < 1/256) (hb : 0 < β)
    (hr : 2 ≤ r) (hb' : β ≤ 1/(8*(r:ℝ))) (B : Graph V) (S : Finset V)
    (ha : ∀ E ∈ B, ∀ F ∈ B, F ⊆ E → F = E)
    (hw : ∀ E ∈ B, E.Nonempty ∧ E.card ≤ r)
    (fresh : ∀ E ∈ B, Disjoint S E)
    (initial : Budget (128*q) β B S) : Nonempty (Subtree r q β B S) := by
  have hp : 0 < 128*q := by positivity
  have hp' : 128*q < 1/2 := by linarith
  have hB : ∅ ∉ B := fun he => not_nonempty_empty (hw _ he).1
  by_cases stop : ∀ E ∈ B, ∀ U : Finset V, U.Nonempty → U ⊂ E →
      deficit B (mu (128*q) B) U ≤ β * U.card
  · refine ⟨⟨leafPlan B,{S},leafTree B S,?_,(fun _ _ => rfl),?_⟩⟩
    · intro T hT
      obtain rfl := mem_singleton.mp hT
      refine ⟨Subset.rfl, ?_⟩
      intro E he hs
      obtain ⟨u,hu⟩ := (hw E he).1
      exact disjoint_left.mp (fresh E he) (hs hu) hu
    · intro T hT
      obtain rfl := mem_singleton.mp hT
      refine ⟨key_size hq hq' hb hB initial, fun F hf => (hw F hf).2,
        ⟨ha,fun F hf => (hw F hf).1,fresh,initial,mu_terminal hp hp' hB hb.le stop ?_⟩⟩
      intro E he
      have hpos : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
      apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hw E he).2) hb.le).trans
      have hh := (le_div_iff₀ (by positivity : 0 < 8*(r:ℝ))).mp hb'
      linarith
  push Not at stop
  obtain ⟨E,he,U,hu,hs,bad⟩ := stop
  obtain ⟨yes⟩ := build_subtree hq hq' hb hr hb' _ (S ∪ U) (trim_antichain _)
    (trim_yes_size ha he hs hw) (fresh_yes fresh U) (yes_budget hp hp' hb hB initial U bad)
  obtain ⟨no⟩ := build_subtree hq hq' hb hr hb' _ S (trim_antichain _)
    (trim_no_size he hu hs hw) (fresh_no fresh he hs) (no_budget hp hp' initial U)
  exact join_subtrees U yes.untrim no.untrim
termination_by edgeMass B
decreasing_by
  · exact trim_yes_lt he hu hs
  · exact trim_no_lt he hs

/-- The full input needed by the signed partition theorem for every finite
vertex set. There is no parameter indexing an unconstructed tree. -/
theorem decision_tree (V : Type*) [Fintype V] [DecidableEq V] : DecisionTreeInput V := by
  intro H r q β hr hq hq' hb hb' hw
  have h0 : Budget (128*q) β (trim H) ∅ := by
    exact root_budget (by positivity) (by linarith)
  obtain ⟨a⟩ := build_subtree hq hq' hb hr hb' (trim H) ∅ (trim_antichain _)
    (trim_size hw) (by simp) h0
  let b := a.untrim
  exact ⟨⟨b.plan,b.keys,b.tree,fun T ht => (b.data T ht).1,
    fun T ht => (b.data T ht).2.1,fun T ht => ⟨_,(b.data T ht).2.2.terminal⟩⟩⟩

/-- Disjoint exact signed sparsification with the simultaneous link bounds.
This result requires only the width and rate premises. -/
theorem exact_signed {X : Type*} [Fintype X] [DecidableEq X]
    (H : Graph (Lit X)) {r : ℕ} (hr : 2 ≤ r) (hw : ∀ E ∈ H, E.card ≤ r)
    {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) : SignedBound H r ε :=
  signed_sparsification (decision_tree (Lit X)) H hr hw he h1

end Flagship.Containers
