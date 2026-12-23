import RoundProjection

/-!
# Singleton tests and the projected demand
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def heat (A : Graph V) (b : Finset V → ℝ) (X : Finset V) (v : V) :=
  ∑ S ∈ A, if S ⊆ X ∧ v ∈ S then b S else 0

def hot (A : Graph V) (b : Finset V → ℝ) (X : Finset V) :=
  X.filter fun v => 1/4 ≤ heat A b X v

theorem in_or_out (hs : S.Nonempty) (hb : 0 ≤ b S) (X E : Finset V) :
    (if S ⊆ E then b S else 0) ≤
    (if (S \ X).Nonempty ∧ S \ X ⊆ E \ X then b S else 0) +
    ∑ v ∈ E ∩ X, if S ⊆ X ∧ v ∈ S then b S else 0 := by
  have hn (v : V) (_ : v ∈ E ∩ X) :
      0 ≤ (if S ⊆ X ∧ v ∈ S then b S else 0) := by split <;> positivity
  by_cases he : S ⊆ E
  · rw [if_pos he]
    by_cases h : S ⊆ X
    · obtain ⟨v,hv⟩ := hs
      have hi := single_le_sum hn (mem_inter.mpr ⟨he hv,h hv⟩)
      rw [if_pos ⟨h,hv⟩] at hi
      exact le_add_of_nonneg_of_le (by split <;> positivity) hi
    rw [if_pos (And.intro (sdiff_nonempty.mpr h) (sdiff_subset_sdiff he Subset.rfl))]
    exact le_add_of_nonneg_right (sum_nonneg hn)
  rw [if_neg he]
  exact add_nonneg (by split <;> positivity) (sum_nonneg hn)

theorem residue (hs : ∀ S ∈ A, S.Nonempty) (hb : ∀ S ∈ A, 0 ≤ b S)
    (E X : Finset V) :
    full A b E ≤ projected A b X (E \ X) + ∑ v ∈ E ∩ X, heat A b X v := by
  unfold full projected heat
  rw [sum_comm (s:=E ∩ X),←sum_add_distrib]
  exact sum_le_sum fun S h => in_or_out (hs S h) (hb S h) X E

theorem enough (hs : ∀ S ∈ A, S.Nonempty) (hb : ∀ S ∈ A, 0 ≤ b S)
    (he : E.Nonempty) (hd : (E.card:ℝ) - 1/2 ≤ full A b E)
    (hx : ∀ v ∈ E, v ∉ hot A b X) : thick A b X (E \ X) := by
  have h₀ : ∑ v ∈ E ∩ X, heat A b X v ≤ ((E ∩ X).card:ℝ) * (1/4) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun v hv => le_of_not_ge fun h =>
      hx v (mem_inter.mp hv).1 (mem_filter.mpr ⟨(mem_inter.mp hv).2,h⟩)
  have h₁ : ((E \ X).card:ℝ) + (E ∩ X).card = E.card := by
    exact_mod_cast card_sdiff_add_card_inter E X
  have h₂ := residue hs hb E X
  refine ⟨?_,by linarith [Nat.cast_nonneg (α:=ℝ) (E ∩ X).card]⟩
  by_contra h
  have hu := not_nonempty_iff_eq_empty.mp h
  have h₃ : 1 ≤ (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  have h₄ : projected A b X ∅ = 0 :=
    sum_eq_zero fun S _ => if_neg fun h => h.1.ne_empty (subset_empty.mp h.2)
  rw [hu,h₄] at h₂
  simp only [hu,card_empty,Nat.cast_zero] at h₁
  linarith

end
end Flagship.Containers.Routing.Rounding
