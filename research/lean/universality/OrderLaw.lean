import HitDivisible

/-!
# Finite orders represented by all their initial segments
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

inductive Run : Finset V → Finset (Finset V) → Prop
  | empty : Run ∅ {∅}
  | grow {W : Finset V} {P : Finset (Finset V)} {v : V} (hp : Run W P) (hv : v ∉ W) :
      Run (insert v W) (insert (insert v W) P)

theorem Run.first (h : Run W P) : ∅ ∈ P := by
  induction h with
  | empty => simp
  | grow _ _ ih => exact mem_insert_of_mem ih

theorem Run.last (h : Run W P) : W ∈ P := by
  cases h with
  | empty => simp
  | grow => exact mem_insert_self ..

theorem Run.within (h : Run W P) (hs : S ∈ P) : S ⊆ W := by
  induction h with
  | empty => simpa using (mem_singleton.mp hs).subset
  | grow _ _ ih =>
    rcases mem_insert.mp hs with he|he
    · exact he.subset
    exact (ih he).trans (subset_insert ..)

theorem Run.chain (h : Run W P) (hs : S ∈ P) (ht : T ∈ P) :
    S ⊆ T ∨ T ⊆ S := by
  induction h with
  | empty => simp_all
  | grow h hv ih =>
    rcases mem_insert.mp hs with rfl|hs
    · exact Or.inr ((h.grow hv).within ht)
    rcases mem_insert.mp ht with rfl|ht
    · exact Or.inl ((h.within hs).trans (subset_insert ..))
    exact ih hs ht

theorem Run.at_size (h : Run W P) (hk : k ≤ W.card) :
    ∃ S ∈ P, S.card = k := by
  induction h with
  | empty => simp_all
  | @grow W P v h hv ih =>
    rw [card_insert_of_notMem hv] at hk
    by_cases hl : k ≤ W.card
    · obtain ⟨S,hs,hc⟩ := ih hl
      exact ⟨S,mem_insert_of_mem hs,hc⟩
    exact ⟨_,mem_insert_self ..,by rw [card_insert_of_notMem hv]; omega⟩

theorem Run.predecessor (h : Run W P) (hs : S ∈ P) (he : S.Nonempty) :
    ∃ v ∈ S, S.erase v ∈ P := by
  induction h with
  | empty => simp_all
  | @grow W P v h hv ih =>
    rcases mem_insert.mp hs with rfl|hs
    · exact ⟨v,mem_insert_self ..,by rw [erase_insert hv];exact mem_insert_of_mem h.last⟩
    obtain ⟨y,hy,ht⟩ := ih hs
    exact ⟨y,hy,mem_insert_of_mem ht⟩

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
