import SplitGridIndependent

/-!
# Finite tests with the edge relation reconstructed from the candidate sets
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- It suffices to enumerate families of subsets. The largest permissible
neighbor set of a is the set of b which never occur together with a. -/
def avoidsTogether (D : Finset (Finset (Fin n))) (a b : Fin n) : Prop :=
  ∀ Y ∈ D, a ∈ Y → b ∉ Y

instance (D : Finset (Finset (Fin n))) (a b : Fin n) : Decidable (avoidsTogether D a b) := by
  unfold avoidsTogether
  infer_instance

/-- A finite obstruction has no edge data and no weights. -/
def gridObstruction (k m : ℕ) (D : Finset (Finset (Fin n))) : Prop :=
  D.card = 2^m + 1 ∧
  (∀ X ∈ D, (univ \ X).card < k*(m+1)) ∧
  (∀ X ∈ D, ∀ a ∈ univ \ X, k ≤ (X.filter (avoidsTogether D a)).card) ∧
  (∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → k < (X \ Y).card)

instance (D : Finset (Finset (Fin n))) : Decidable (gridObstruction k m D) := by
  unfold gridObstruction
  infer_instance

/-- A finite (generally very large) test for the entire k-grid assertion. -/
def gridTest (k : ℕ) : Prop :=
  ∀ m : Fin (2*k-1), ∀ n : Fin (2*(k*(m.val+1)-1)),
    ∀ D : Finset (Finset (Fin n.val)), ¬ gridObstruction k m.val D

instance (k : ℕ) : Decidable (gridTest k) := by
  unfold gridTest
  infer_instance

theorem gridObstruction.realization {D : Finset (Finset (Fin n))}
    (h : gridObstruction k m D) :
    DominatingIndependent univ (fun a b => a ≠ b ∧ avoidsTogether D a b)
      k (k*(m+1)-1) D := by
  refine ⟨fun _ _ => subset_univ _,?_,?_,?_⟩
  · exact fun X hX _ ha _ hb hh => hh.2 X hX ha hb
  · intro X hX a ha
    refine (h.2.2.1 X hX a ha).trans (card_le_card ?_)
    intro b hb
    obtain ⟨hb,hr⟩ := mem_filter.mp hb
    simp only [mem_filter]
    exact ⟨hb,fun he => (mem_sdiff.mp ha).2 (he.symm ▸ hb),hr⟩
  intro X hX
  have ht := h.2.1 X hX
  omega

end Flagship.Containers.Routing.Precision.Spectrum.Split
