import OverlapTiles

/-!
# The pieces from any fixed choice of pairs are mutually disjoint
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

theorem tile_ok {o : Option (Fin b)} (h : A ∈ sol (tile u a d o)) :
    ∀ i j, i ≠ j → A (pos u i) = true ∨ A (pos u j) = true := by
  intro i j he
  cases o with
  | some l =>
    have hf := fixed_iff.mp (show A ∈ sol (fixed u l) from h)
    simp only [hf,decide_eq_true_eq]
    grind
  | none =>
    obtain ⟨h₁,h₂⟩ := free_iff.mp (show A ∈ sol (free u a d) from h)
    by_cases h : i = a ∨ i = d
    · by_cases h' : j = a ∨ j = d
      · rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;> tauto
      exact Or.inr (h₂ j (not_or.mp h').1 (not_or.mp h').2)
    exact Or.inl (h₂ i (not_or.mp h).1 (not_or.mp h).2)

def assign (a d : Fin b) (o : Option (Fin b)) :=
  if o = some a ∨ o = some d then none else o

theorem fixed_read : read w ∈ sol (fixed u a) ↔ w u = some a := by
  rw [fixed_iff]
  constructor
  · intro h
    exact (zero_pos w).mp ((h a).trans (by simp))
  intro h j
  by_cases he : a = j
  · subst j; simp [h]
  simp [he,h]

theorem free_read (h : a ≠ d) :
    read w ∈ sol (free u a d) ↔ w u = none ∨ w u = some a ∨ w u = some d := by
  rw [free_iff]
  cases hw : w u with
  | none => simp [hw]
  | some l =>
    simp only [read_pos,hw,ne_eq,Option.some.injEq,reduceCtorEq,false_or]
    constructor
    · intro hh
      by_contra he
      exact hh.2 l (not_or.mp he).1 (not_or.mp he).2 rfl
    grind

theorem tile_word {o : Option (Fin b)} (h : a ≠ d) (ho : o ≠ some a ∧ o ≠ some d) :
    read w ∈ sol (tile u a d o) ↔ o = assign a d (w u) := by
  cases o with
  | none =>
    rw [show tile u a d none = free u a d from rfl,free_read h]
    unfold assign
    split <;> grind
  | some l =>
    rw [show tile u a d (some l) = fixed u l from rfl,fixed_read]
    unfold assign
    split <;> grind

end
end Flagship.Binary.Multiplicity
