import BlockIndependent

/-!
# The probability for a pair of clauses
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability
variable {L : Graph (Lit V)} {E₁ E₂ R₀ : Finset (Lit V)} {l₁ l₂ : Lit V}

theorem no_rows (W : Finset V) :
    probSat ∅ W (fun _ => 1/2) = 1 := by simp [probSat,Satisfies,mean_const]

theorem dark_clause (he : coherent E₁) (hw : E₁ ⊆ literals W) :
    mean W (fun _ => 1/2) (dark ∅ E₁) = (1/2:ℝ)^E₁.card := by
  rw [fresh_probability he hw (by simp),no_rows,mul_one]

theorem dark_any (hw : E₁ ⊆ literals W) :
    mean W (fun _ => 1/2) (dark ∅ E₁) ≤ (1/2:ℝ)^E₁.card := by
  by_cases he : coherent E₁
  · exact (dark_clause he hw).le
  unfold coherent at he
  push Not at he
  obtain ⟨v,ht,hf⟩ := he
  have hz : dark ∅ E₁ = (fun _ => 0) := by
    funext Y
    have hn : ¬silent E₁ Y := by
      intro h
      cases h₀ : assign Y v with
      | false => exact h _ hf h₀
      | true => exact h _ ht h₀
    simp [dark,hn]
  rw [hz,mean_const]
  positivity

theorem ie (E F : Finset (Lit V)) (W : Finset V) :
    probSat {E,F} W (fun _ => 1/2) + (mean W (fun _ => 1/2) (dark ∅ E) +
      mean W (fun _ => 1/2) (dark ∅ F)) =
      1 + mean W (fun _ => 1/2) (dark ∅ (E ∪ F)) := by
  rw [probSat,←Rounding.both,←Rounding.both]
  refine Eq.trans ?_ (congrArg (· + mean W (fun _ => 1/2) (dark ∅ (E ∪ F)))
    (mean_const W (fun _ => 1/2) 1))
  rw [←Rounding.both]
  apply congrArg (mean W _)
  funext Y
  have he : silent (E ∪ F) Y ↔ silent E Y ∧ silent F Y := by
    simp only [silent,mem_union,or_imp,forall_and]
  have hn : Satisfies ∅ (assign Y) := by simp [Satisfies]
  have hi : Satisfies {F} (assign Y) ↔ ¬silent F Y := (fail ∅ F Y).trans (and_iff_right hn)
  by_cases h₁ : silent E Y <;> by_cases h₂ : silent F Y <;>
    simp [dark,he,h₁,h₂,fail,hn,hi]

end Stability

end
end Flagship.Containers.Routing.Transversal
