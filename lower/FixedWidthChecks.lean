import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Rat

/-! Three finite steps for the sampled fixed-width argument. No result
about sampling, soundness or sparsification is assumed as an axiom. -/

open scoped BigOperators
namespace FixedWidthChecks

/-- A falsified clause at a missing edge cannot use all k positions for
positive literals of that edge. The three finite sets count disjoint
categories of literals: internal positive, internal negative, and external. -/
theorem omitted_support {α β : Type*} (e P B : Finset α) (E : Finset β) (k : ℕ)
    (edge : e.card = k) (contained : P ⊆ e)
    (width : P.card + B.card + E.card ≤ k)
    (different : ¬ (P = e ∧ B = ∅ ∧ E = ∅)) :
    P.card ≤ k - 1 := by
  by_contra! bad
  have hp : k ≤ P.card := by omega
  have he : P = e := Finset.eq_of_subset_of_card_le contained (edge ▸ hp)
  have hb : B.card = 0 := by omega
  have hx : E.card = 0 := by omega
  exact different ⟨he, Finset.card_eq_zero.mp hb, Finset.card_eq_zero.mp hx⟩

/-- Numeric implication for the independently marked blocks: if the
expected number of blocked marked incidences is at least ptT/8 and at
most T times the expected good count plus ptT/24, then the expected
good count is at least pt/12. The two expectations are hypotheses. -/
theorem marked_good_average (p t T g b : ℚ) (hT : 0 < T)
    (hlow : p*t*T/8 ≤ b) (hhigh : b ≤ T*g + (T/24)*(p*t)) :
    p*t/12 ≤ g := by
  have h : T*(p*t/12) ≤ T*g := by linarith
  exact (mul_le_mul_iff_right₀ hT).mp h

/-- If each sampled zero set misses at least one variable of e, then
one (k-1)-face of e remains satisfied by at least the fraction
(k-1)/k of all samples. The conclusion is stated without division. -/
theorem retain_face {α : Type*} [DecidableEq α]
    (e : Finset α) (R : Finset (Finset α)) (he : e.Nonempty)
    (satisfies : ∀ z ∈ R, ¬ e ⊆ z) :
    ∃ v ∈ e, (e.card-1)*R.card ≤
      e.card*(R.filter (fun z => ¬ e.erase v ⊆ z)).card := by
  classical
  have row : ∀ z ∈ R, e.card-1 ≤ (e.filter (fun v => ¬ e.erase v ⊆ z)).card := by
    intro z hz
    obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp (satisfies z hz)
    rw [← Finset.card_erase_of_mem ha]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hva, hve⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_filter.mpr ⟨hve, fun h => hna (h (Finset.mem_erase.mpr ⟨hva.symm, ha⟩))⟩
  apply Finset.exists_le_of_sum_le he
  calc
    (∑ _ ∈ e, (e.card-1)*R.card) = e.card*(∑ _ ∈ R, (e.card-1)) := by
      simp [Nat.mul_comm]
    _ ≤ e.card*(∑ z ∈ R, (e.filter (fun v => ¬ e.erase v ⊆ z)).card) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum row)
    _ = ∑ v ∈ e, e.card*(R.filter (fun z => ¬ e.erase v ⊆ z)).card := by
      simp only [Finset.card_filter, ← Finset.mul_sum]
      rw [Finset.sum_comm]

#print axioms omitted_support
#print axioms marked_good_average
#print axioms retain_face
end FixedWidthChecks
