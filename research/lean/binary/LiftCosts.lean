import LiftEmbedding

/-!
# Two charging conventions for each of the four resources
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ γ : ℝ}
variable {V V' : Piece n b} {full : Bool}

abbrev Cost := ∀ n b : ℕ, Piece n b → ℝ → Prop

def clauses : Cost := fun n _ V C => (V.card:ℝ) ≤ n*C
def literals : Cost := fun n _ V C => (Containers.literalCount V:ℝ) ≤ n*C
def signs : Cost := fun _ _ V C => ∀ l, (Containers.literalOcc V l:ℝ) ≤ C
def varPeak : Cost := fun _ _ V C => ∀ v, (Containers.variableOcc V v:ℝ) ≤ C

/-- The cost agrees on formulas with no extra coordinates and bounds the
cost of every literal of every observed clause. -/
structure Fits (full : Bool) (Q : Cost) (P : Resource) : Prop where
  upper : ∀ {n : ℕ} {F : CNF n} {C : ℝ}, P n F C → Q n 0 (plain 0 F) C
  lower : ∀ {n b : ℕ} {V : Piece n b} {C : ℝ}, Q n b (bill full V) C → P n (observed V) C

theorem fits_clauses (full : Bool) : Fits full clauses count := by
  constructor
  · intro n F C h
    simpa [clauses,count,plain_card] using h
  intro n b V C h
  have hh := card_le_card (include_original full V)
  rw [plain_card] at hh
  exact (Nat.cast_le.mpr hh).trans h

theorem fits_literals (full : Bool) : Fits full literals slots := by
  constructor
  · intro n F C h
    simpa [literals,slots,plain_slots] using h
  intro n b V C h
  have hh : Containers.literalCount (plain b (observed V)) ≤
      Containers.literalCount (bill full V) :=
    sum_le_sum_of_subset (include_original full V)
  rw [plain_slots] at hh
  exact (Nat.cast_le.mpr hh).trans h

theorem sign_le (full : Bool) (V : Piece n b) (l : Fin n × Bool) :
    degree (observed V) l ≤ Containers.literalOcc (bill full V) (.inl l.1,l.2) := by
  rw [← plain_degree _ b l]
  exact card_le_card (filter_subset_filter _ (include_original full V))

theorem fits_signs (full : Bool) : Fits full signs sign := by
  constructor
  · intro n F C h
    rintro ⟨v,c⟩
    cases v with
    | inl v =>
      rw [plain_degree _ _ (v,c)]
      exact h _
    | inr v => exact Fin.elim0 v
  intro n b V C h l
  exact (Nat.cast_le.mpr (sign_le full V l)).trans (h _)

theorem fits_variables (full : Bool) : Fits full varPeak variableCost := by
  constructor
  · intro n F C h v
    cases v with
    | inl v =>
      rw [plain_variable]
      exact h _
    | inr v => exact Fin.elim0 v
  intro n b V C h v
  have hs : Containers.variableOcc (observed V) v ≤
      Containers.variableOcc (bill full V) (.inl v) :=
    Nat.add_le_add (sign_le full V (v,true)) (sign_le full V (v,false))
  exact (Nat.cast_le.mpr hs).trans (h _)

end
end Flagship.Binary.Lift
