import DecisionTree
import Occurrence
import Flagship

/-!
# Common-model bounds

This module checks the semantic match between the upper and lower papers.
The alphabet, sign convention, variable count, exact union and width are the
ones used by the uniform impossibility theorem.
-/
open Finset Filter
noncomputable section
namespace Flagship
namespace Containers

theorem exact_partition {X : Type*} [Fintype X] [DecidableEq X]
    (H : Graph (Lit X)) {r : ℕ} (hr : 2 ≤ r) (hw : ∀ E ∈ H, E.card ≤ r)
    {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) : OccurrenceBound H r ε :=
  occurrence_bound (exact_signed H hr hw he h1) hr he h1
end Containers

open Rate Containers

/-- Existence for every input size, in the same Fin n representation as
the lower bound. The partition is disjoint and empty cells are discarded. -/
theorem upper {n k : ℕ} (H : CNF n) (hk : 2 ≤ k) (hw : width k H)
    {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ (2:ℝ) ^ (ε * n) ∧
      covered G = sol H ∧
      (∀ i j, ∀ x ∈ sol (G i), x ∈ sol (G j) → i = j) ∧
      ∀ i, width k (G i) ∧ (G i).card ≤ literalCount (G i) ∧
        (literalCount (G i):ℝ) ≤ n * occLimit k ε ∧
        (∀ v, (variableOcc (G i) v:ℝ) ≤ occLimit k ε) := by
  obtain ⟨K,f,hK,hs,hg⟩ := exact_partition (X:=Fin n) H hk hw he h1
  let e := (Fintype.equivFin ↥K).symm
  refine ⟨_,fun i => f (e i), ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    rwa [Fintype.card_fin] at hK
  · ext x
    constructor
    · rintro ⟨i,hx⟩
      exact (hs x).1.mpr ⟨_,(e i).property,hx⟩
    · intro hx
      obtain ⟨S,hS,hm⟩ := (hs x).1.mp hx
      obtain ⟨i,hi⟩ := e.surjective ⟨S,hS⟩
      refine ⟨i,?_⟩
      change x ∈ sol (f (e i))
      rw [hi]
      exact hm
  · intro i j x hi hj
    exact e.injective (Subtype.ext ((hs x).2 _ (e i).property _ (e j).property hi hj))
  · intro i
    obtain ⟨_,hw',_,_,hv,hc,_,ht⟩ := hg _ (e i).property
    rw [Fintype.card_fin] at ht
    exact ⟨hw', hc, ht, hv⟩

/-- Feasibility with an arbitrary polynomially bounded piece prefactor. -/
def Feasible (k : ℕ) (ε D : ℝ) : Prop :=
  ∃ P : ℕ → ℝ, PolyBound P ∧ ∀ᶠ n : ℕ in atTop,
    ∀ H : CNF n, width k H →
      ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ P n * (2:ℝ) ^ (ε*n) ∧
        covered G = sol H ∧ ∀ i, width k (G i) ∧ ((G i).card:ℝ) ≤ n * D

theorem upper_feasible {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) :
    Feasible k ε (occLimit k ε) := by
  refine ⟨fun _ => 1,⟨1,0,zero_le_one,Eventually.of_forall (by simp)⟩,
    Eventually.of_forall ?_⟩
  intro n H hw
  obtain ⟨M,G,hm,hc,_,h⟩ := upper H hk hw he h1
  refine ⟨M,G,by simpa using hm,hc, fun i =>
    ⟨(h i).1,(Nat.cast_le.mpr (h i).2.1).trans (h i).2.2.1⟩⟩

theorem lower_infeasible {k : ℕ} (hk : 2000 ≤ k) :
    ¬ Feasible k (epsilon (1/512000) k) ((constant (1/512000) * k / epsilon (1/512000) k)^k) := by
  rintro ⟨P,hP,h⟩
  obtain ⟨H,hin,hl⟩ := exact_obstruction k hk
  obtain ⟨m,hm,hm'⟩ := ((hl P hP).and ((size_tendsto (by omega : 0 < k)).eventually h)).exists
  have hw : width k (copies k m H) := fun c hc => ((positive_copies hin m).1 c hc).1.le
  obtain ⟨M,G,hM,hc,hg⟩ := hm' _ hw
  obtain ⟨i,hi⟩ := hm (fun j => (hg j).1) hc hM
  exact hi.2.1.not_ge (hg i).2

end Flagship
