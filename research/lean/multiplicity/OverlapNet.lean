import OverlapProducts

/-!
# Covering full words suffices to cover every partial assignment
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
variable (P : Palette b k) (r : Word t k) (z : Word t b)

def meets (i : Fin k) (a : Fin b) := a = P.left i ∨ a = P.right i

def score := (univ.filter fun u => P.meets (r u) (z u)).card

def Net (s : ℕ) (r : Fin m → Word t k) :=
  ∀ z : Word t b, ∃ i, s ≤ P.score (r i) z

theorem dominates (w : Pattern t b) (hz : ∀ u a, w u = some a → z u = a) :
    P.score r z ≤ blanks (P.pick r w) := by
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hi := (mem_filter.mp hi).2
  unfold pick assign
  cases hw : w i with
  | none => simp
  | some j =>
    change z i = _ ∨ z i = _ at hi
    rw [hz i _ hw] at hi
    simp [hi]

variable {P : Palette b k} {r : Fin m → Word t k}
abbrev Items (P : Palette b k) (s : ℕ) (r : Fin m → Word t k) :=
  {i : Fin m × Pattern t b // P.regular (r i.1) i.2 ∧ s ≤ blanks i.2}

def piece (j : Items P s r) := P.build (r j.1.1) j.1.2

theorem Net.hits (h : P.Net s r) (hb : 0 < b) (A : Assignment (t*b))
    (ha : A ∈ sol (blocks t b)) : ∃ i : Items P s r, A ∈ sol (piece i) := by
  obtain ⟨w,rfl⟩ := encode ha
  let z : Word t b := fun u => (w u).getD ⟨0,hb⟩
  obtain ⟨i,hi⟩ := h z
  have hu := P.dominates (r i) z w (fun u a he => by simp [z,he])
  exact ⟨⟨(i,_),P.picks (r i) w,hi.trans hu⟩,(P.decoder _ _ (P.picks (r i) w) w).mpr rfl⟩

theorem unique {i j : Items P s r} (he : i.1.1 = j.1.1)
    (hi : A ∈ sol (piece i)) (hj : A ∈ sol (piece j)) : i = j := by
  obtain ⟨w,rfl⟩ := encode (P.safe _ _ hi)
  have h₁ := (P.decoder _ _ i.2.1 w).mp hi
  have h₂ := (P.decoder _ _ j.2.1 w).mp hj
  apply Subtype.ext
  apply Prod.ext he
  exact h₁.trans (by rw [he,h₂])
end Palette

end
end Flagship.Binary.Multiplicity
