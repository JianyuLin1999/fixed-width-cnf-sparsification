import BlockClauses

/-!
# Zero loss forces full clauses on disjoint variables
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

def apartVars (E F : Finset (Lit V)) := ∀ l ∈ E, ∀ m ∈ F, l.1 ≠ m.1

def matching (k : ℕ) (L : Graph (Lit V)) :=
  (∀ E ∈ L, E.card = k) ∧ ∀ E ∈ L, ∀ F ∈ L, E ≠ F → apartVars E F

theorem same (he : E₀.card ≤ k) (h : pairLoss k E₀ E₀ = 0) (hk : 0 < k) :
    E₀.card = k := by
  have ht : k * k ≤ k * E₀.card := by
    apply Nat.sub_eq_zero_iff_le.mp
    simpa [pairLoss,sq,oppositeCount] using h
  exact le_antisymm he (le_of_mul_le_mul_left ht hk)

theorem unequal (he : E₀.card = k) (hf : F₀.card = k) (hn : E₀ ≠ F₀)
    (h : pairLoss k E₀ F₀ = 0) : apartVars E₀ F₀ := by
  rw [both_full he hf] at h
  have hs : (E₀ ∩ F₀).card < k := by
    by_contra ht
    have h₁ := eq_of_subset_of_card_le (inter_subset_left (s₁:=E₀) (s₂:=F₀))
      (by omega)
    have h₂ := eq_of_subset_of_card_le (show E₀ ∩ F₀ ⊆ F₀ from inter_subset_right) (by omega)
    exact hn (h₁.symm.trans h₂)
  have hi : E₀ ∩ F₀ = ∅ := card_eq_zero.mp
    ((Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right h)).resolve_right (by omega))
  have hd := disjoint_iff_inter_eq_empty.mpr hi
  have hc : oppositeCount E₀ F₀ = 0 := by omega
  intro l hl m hm hv
  have he' : l ≠ m := by rintro rfl; exact disjoint_left.mp hd hl hm
  have hm' : negLit l = m := by
    rcases l with ⟨i,x⟩
    rcases m with ⟨j,y⟩
    change i = j at hv
    subst j
    cases x <;> cases y <;> simp [negLit] at he' ⊢
  have hpos : 0 < oppositeCount E₀ F₀ := card_pos.mpr
    ⟨l,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hl,disjoint_left.mp hd hl⟩,
      hm'.symm ▸ (mem_sdiff.mpr ⟨hm,disjoint_right.mp hd hm⟩ : m ∈ F₀ \ E₀)⟩⟩
  omega

end Stability

end
end Flagship.Containers.Routing.Transversal
