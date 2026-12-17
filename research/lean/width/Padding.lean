import Geometry

/-! # Padding a positive block at a permanently true anchor -/

namespace Flagship.Padding
open Finset Rate

/-- A single k-clause can mention any prescribed variable together with
the anchor. The two coordinates are allowed to coincide. -/
lemma through_pair {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (v w : Fin n) :
    ∃ c : Clause n, c.card = k ∧ (∀ l ∈ c, l.2 = true) ∧
      (v,true) ∈ c ∧ (w,true) ∈ c := by
  have h : ({v,w} : Finset (Fin n)).card ≤ k := by
    refine (card_insert_le v {w}).trans ?_
    rw [card_singleton]; exact hk
  obtain ⟨A,ha,hcard⟩ := exists_superset_card_eq h (by simpa using hn)
  let e : Fin n ↪ Fin n × Bool := ⟨fun i => (i,true), fun _ _ he => congrArg Prod.fst he⟩
  refine ⟨A.map e, (card_map _).trans hcard, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    rfl
  · exact mem_map.mpr ⟨v, ha (by simp), rfl⟩
  · exact mem_map.mpr ⟨w, ha (by simp), rfl⟩

theorem complete {k : ℕ} (hk : 2000 ≤ k) (H : CNF (height k)) (v : Fin (height k))
    (h : ∀ c ∈ H, c.card = k ∧ ∀ l ∈ c, l.2 = true) :
    ∃ H' : CNF (height k), H ⊆ H' ∧ positiveInput k H' ∧
      (∀ b ∈ sol H, b v = true → b ∈ sol H') := by
  have hn : k ≤ height k := Nat.le_mul_of_pos_right k (by positivity)
  choose c hc hp hv hw using through_pair (by omega : 2 ≤ k) hn v
  refine ⟨H ∪ univ.image c, subset_union_left, ⟨?_, ?_⟩, ?_⟩
  · intro C hC
    rcases mem_union.mp hC with hC | hC
    · exact h C hC
    · obtain ⟨w,_,rfl⟩ := mem_image.mp hC
      exact ⟨hc w,hp w⟩
  · intro w
    exact ⟨c w, mem_union_right _ (mem_image_of_mem _ (mem_univ w)), hw w⟩
  · intro b hb htrue C hC
    rcases mem_union.mp hC with hC | hC
    · exact hb C hC
    · obtain ⟨w,_,rfl⟩ := mem_image.mp hC
      exact ⟨(v,true), hv w, htrue⟩

end Flagship.Padding
