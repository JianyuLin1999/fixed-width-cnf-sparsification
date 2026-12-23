import BlockUniform

/-!
# Falsifying specified literals by fair independent bits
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

variable {L K : Graph (Lit V)} {P₀ Q₀ E₀ F₀ R₀ : Finset (Lit V)} {l₀ : Lit V}

def silent (E : Finset (Lit V)) (Y : Finset V) := ∀ l ∈ E, assign Y l.1 ≠ l.2

def dark (L : Graph (Lit V)) (E : Finset (Lit V)) (Y : Finset V) : ℝ :=
  if Satisfies L (assign Y) ∧ silent E Y then 1 else 0

def unseen (L : Graph (Lit V)) (v : V) := ∀ E ∈ L, ∀ l ∈ E, l.1 ≠ v

theorem fixed_bit (h : unseen L v) (Y : Finset V) :
    Satisfies L (assign (insert v Y)) ↔ Satisfies L (assign Y) := by
  have ht (F : Finset (Lit V)) (hf : F ∈ L) (l : Lit V) (hl : l ∈ F) :
      assign (insert v Y) l.1 = assign Y l.1 := by simp [assign,h F hf l hl]
  constructor
  · intro hu E he
    obtain ⟨l,hl,hx⟩ := hu E he
    exact ⟨l,hl,(ht E he l hl).symm.trans hx⟩
  intro hu E he
  obtain ⟨l,hl,hx⟩ := hu E he
  exact ⟨l,hl,(ht E he l hl).trans hx⟩

theorem dark_fixed (h : unseen L v) (hh : ∀ l ∈ E₀, l.1 ≠ v) (Y : Finset V) :
    dark L E₀ (insert v Y) = dark L E₀ Y := by
  have he : silent E₀ (insert v Y) ↔ silent E₀ Y := by
    refine forall_congr' fun l => forall_congr' fun hl => ?_
    simp [assign,hh l hl]
  rw [dark,dark,fixed_bit h,he]

theorem dark_cases (h : unseen L v) (hh : ∀ l ∈ E₀, l.1 ≠ v) (hv : v ∉ Y) (s : Bool) :
    dark L (insert (v,s) E₀) Y + dark L (insert (v,s) E₀) (insert v Y) = dark L E₀ Y := by
  have eq (Q : Finset V) :
      dark L (insert (v,s) E₀) Q = if assign Q v = s then 0 else dark L E₀ Q := by
    by_cases hc : assign Q v = s <;> simp [dark,silent,hc]
  rw [eq,eq,dark_fixed h hh]
  cases s <;> simp [assign,hv]

end Stability

end
end Flagship.Containers.Routing.Transversal
