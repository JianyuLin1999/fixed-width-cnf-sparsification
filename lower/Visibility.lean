import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Visibility for a positive CNF with arbitrary fixed width.
A letter `Z` is the set of variables made false. -/
namespace ExactSparsification.Visibility
open Finset

variable {V : Type*} [DecidableEq V]

/-- Every satisfying letter survives at least k−1 of the k single-vertex
deletions from an original edge. -/
theorem one_letter (e Z : Finset V) (safe : ¬ e ⊆ Z) :
    e.card - 1 ≤ (e.filter (fun x => ¬ e.erase x ⊆ Z)).card := by
  classical
  obtain ⟨a, ha, hz⟩ := Finset.not_subset.mp safe
  have sub : e.erase a ⊆ e.filter (fun x => ¬ e.erase x ⊆ Z) := by
    intro x hx
    obtain ⟨hna, he⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨he, fun bad => hz (bad (mem_erase.mpr ⟨Ne.symm hna, ha⟩))⟩
  simpa [card_erase_of_mem ha] using card_le_card sub

/-- A single (k−1)-subset retains at least (k−1)/k of the sample. -/
theorem popular_face (k : ℕ) (hk : 2 ≤ k) (e : Finset V) (size : e.card = k)
    (R : Finset (Finset V)) (safe : ∀ Z ∈ R, ¬ e ⊆ Z) :
    ∃ P ⊆ e, P.card = k - 1 ∧
        (k-1) * R.card ≤ k * (R.filter (fun Z => ¬ P ⊆ Z)).card := by
  classical
  let score (x : V) := (R.filter (fun Z => ¬ e.erase x ⊆ Z)).card
  have non : e.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx, mx⟩ := e.exists_max_image score non
  refine ⟨e.erase x, erase_subset _ _, (card_erase_of_mem hx).trans (by rw [size]), ?_⟩
  have each (Z : Finset V) (hz : Z ∈ R) : k-1 ≤
      ∑ x ∈ e, (if ¬ e.erase x ⊆ Z then 1 else 0 : ℕ) := by
    simpa [Finset.card_filter, size] using one_letter e Z (safe Z hz)
  have total := sum_le_sum each
  rw [sum_comm] at total
  have cap : (∑ y ∈ e, ∑ Z ∈ R, (if ¬ e.erase y ⊆ Z then 1 else 0 : ℕ)) ≤ ∑ _ ∈ e, score x := by
    apply sum_le_sum
    intro y hy
    simpa [score, Finset.card_filter] using mx y hy
  simpa [score, size, Nat.mul_comm] using total.trans cap

/-- The extended input uses all coordinates, has unchanged width, and keeps
the claimed fraction of distinct sample letters. -/
theorem visible_extension [Fintype V] (k : ℕ) (hk : 2 ≤ k) (H R : Finset (Finset V))
    (non : H.Nonempty) (width : ∀ e ∈ H, e.card = k)
    (safe : ∀ Z ∈ R, ∀ e ∈ H, ¬ e ⊆ Z) :
    ∃ H' R' : Finset (Finset V), H ⊆ H' ∧ R' ⊆ R ∧
      (k-1) * R.card ≤ k * R'.card ∧
      (∀ e ∈ H', e.card = k) ∧ (∀ Z ∈ R', ∀ e ∈ H', ¬ e ⊆ Z) ∧
      (∀ v : V, ∃ e ∈ H', v ∈ e) := by
  classical
  obtain ⟨e, he⟩ := non
  obtain ⟨P, pe, card, large⟩ := popular_face k hk e (width e he) R (fun Z hZ => safe Z hZ e he)
  let extra := (univ \ P).image (fun v => insert v P)
  let R' := R.filter (fun Z => ¬ P ⊆ Z)
  refine ⟨H ∪ extra, R', subset_union_left, filter_subset .., large, ?_, ?_, ?_⟩
  · intro c hc
    rcases mem_union.mp hc with old|new
    · exact width c old
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp new
      rw [card_insert_of_notMem (mem_sdiff.mp hv).2, card]
      omega
  · intro Z hZ c hc sub
    rcases mem_union.mp hc with old|new
    · exact safe Z (mem_filter.mp hZ).1 c old sub
    · obtain ⟨v,_,rfl⟩ := mem_image.mp new
      exact (mem_filter.mp hZ).2 ((subset_insert ..).trans sub)
  · intro v
    by_cases yes : v ∈ P
    · exact ⟨e, mem_union_left _ he, pe yes⟩
    · exact ⟨insert v P, mem_union_right _ (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,yes⟩,rfl⟩),mem_insert_self ..⟩

end ExactSparsification.Visibility
