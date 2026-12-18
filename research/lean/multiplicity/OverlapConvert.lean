import OverlapNet

/-!
# One disjoint layer per row of a covering array of pairs
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

namespace Palette
variable {P : Palette b k} {r : Fin m → Word t k}

theorem Net.scheme (h : P.Net s r) (hb : 0 < b) :
    ∃ n, ∃ C : Fin n → CNF (t*b), Scheme C s ∧ Bounded C m := by
  let n := Fintype.card (Items P s r)
  let e : Fin n ≃ Items P s r := (Fintype.equivFin _).symm
  let C : Fin n → CNF (t*b) := fun j => piece (e j)
  refine ⟨n,C,⟨?_,?_,?_⟩,?_⟩
  · ext A
    constructor
    · rintro ⟨i,hi⟩
      exact P.safe _ _ hi
    intro ha
    obtain ⟨i,hi⟩ := h.hits hb A ha
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,hi⟩
  · intro j
    exact P.binary _ _
  · intro j
    exact (Nat.add_le_add_left (e j).2.2 _).trans (P.size _ _)
  · intro A
    let T := univ.filter fun j => A ∈ sol (C j)
    have ht : T.card ≤ m := by
      rw [← Fintype.card_fin m,←card_univ]
      apply card_le_card_of_injOn (fun j : Fin n => (e j).1.1)
      · exact fun _ _ => mem_univ _
      intro i hi j hj he
      exact e.injective (unique he (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    exact_mod_cast ht

/-- A complete list of pair choices gives a finite endpoint bound. -/
theorem all_rows (P : Palette b k) (hb : 0 < b) (ht : ∀ d, ∃ i, P.meets i d) (t : ℕ) :
    ∃ n, ∃ C : Fin n → CNF (t*b), Scheme C t ∧ Bounded C ((k:ℝ)^t) := by
  let e := (Fintype.equivFin (Word t k)).symm
  have he : P.Net t e := by
    intro z
    choose y hy using fun u => ht (z u)
    obtain ⟨i,rfl⟩ := e.surjective y
    exact ⟨i,by simp [score,hy]⟩
  simpa [Word,Fintype.card_fun] using he.scheme hb
end Palette

end
end Flagship.Binary.Multiplicity
