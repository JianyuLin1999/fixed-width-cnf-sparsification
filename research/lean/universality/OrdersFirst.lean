import OrdersMean

/-!
# First hitting time with an explicit sentinel
-/
namespace Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
open Finset Function Filter OrderLaw
open scoped Classical Topology
noncomputable section
variable {V : Type*} [DecidableEq V] {W A : Finset V} {P : Finset (Finset V)}
variable {n m k i j h Δ : ℕ} {p q ρ ε : ℝ}

theorem grow (e : Listing W) (h : i ≤ j) : prefixOf e i ⊆ prefixOf e j := by
  intro v hv
  obtain ⟨k,hk,hv⟩ := (inPrefix e v).mp hv
  exact (inPrefix e v).mpr ⟨k,hk.trans_le h,hv⟩

/-- The value one past the end is used if there is no success. -/
def first (e : Listing W) (A : Finset V → Prop) : ℕ :=
  (insert (W.card+1) ((range (W.card+1)).filter fun i => A (prefixOf e i))).min'
    (insert_nonempty _ _)

theorem first_iff (e : Listing W) (A : Finset V → Prop) (hi : i ≤ W.card) :
    first e A ≤ i ↔ ∃ j ≤ i, A (prefixOf e j) := by
  constructor
  · intro ht
    have hm : first e A ∈ insert (W.card+1)
        ((range (W.card+1)).filter fun j => A (prefixOf e j)) := min'_mem _ _
    rcases mem_insert.mp hm with h|h
    · omega
    exact ⟨_,ht,(mem_filter.mp h).2⟩
  · rintro ⟨j,hj,h⟩
    exact le_trans (min'_le _ j (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))) hj

theorem first_eq (e : Listing W) {A B : Finset V → Prop}
    (h : ∀ i ≤ W.card, A (prefixOf e i) ↔ B (prefixOf e i)) : first e A = first e B := by
  have h' : ((range (W.card+1)).filter fun i => A (prefixOf e i)) =
      ((range (W.card+1)).filter fun i => B (prefixOf e i)) :=
    filter_congr fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold first
  simp only [h']

end
end Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
