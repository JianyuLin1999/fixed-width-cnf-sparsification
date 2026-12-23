import BlockPairError

/-!
# Matching orders for all choices of overlap and polarity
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

theorem half_price (hk : 2 ≤ k) (he : coherent E₁) (hf : coherent E₂)
    (hw : E₁ ⊆ literals W) (hw' : E₂ ⊆ literals W)
    (h₁ : E₁.card = k) (h₂ : E₂.card = k) :
    (k:ℝ)^2 * scalar k ^ 2 ≤ 2 * primeWeight k {E₁,E₂} W := by
  have hh : (2:ℝ) * pairLoss k E₁ E₂ ≤ (k:ℝ)^2 := by exact_mod_cast lost_le hk h₁ h₂
  have ht := exact_price he hf hw hw' h₁ h₂
  rw [←by_size] at ht
  have hn := nn k
  linarith only [ht,mul_le_mul_of_nonneg_right hh (sq_nonneg (scalar k)),
    show 0 ≤ ((E₁ ∩ E₂).card:ℝ) * scalar k * (1/2:ℝ)^k by positivity]

theorem pair_sharp (hk : 2 ≤ k) (he : coherent E₁) (hf : coherent E₂)
    (hw : E₁ ⊆ literals W) (hw' : E₂ ⊆ literals W)
    (h₁ : E₁.card = k) (h₂ : E₂.card = k) :
    gain k (pairLoss k E₁ E₂) * primeWeight k {E₁,E₂} W ≤
      (countSat {E₁,E₂} W:ℝ)/2^W.card ∧
    (countSat {E₁,E₂} W:ℝ)/2^W.card ≤
      (1 + 2 * (pairLoss k E₁ E₂:ℝ) / (k:ℝ)^2) * primeWeight k {E₁,E₂} W := by
  constructor
  · have h : ∀ E ∈ ({E₁,E₂} : Graph (Lit V)), E.card ≤ k := by
      intro E hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> omega
    have hW : ∀ E ∈ ({E₁,E₂} : Graph (Lit V)), E ⊆ literals W := by
      intro E hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    exact one_pair_gain (by omega) h (two_ok he hf) hW
      (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _))
  rw [←proportion,add_mul,one_mul,div_mul_eq_mul_div]
  refine (bound_pair he hf hw hw' h₁ h₂).trans (add_le_add le_rfl ?_)
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left (half_price hk he hf hw hw' h₁ h₂)
    (Nat.cast_nonneg (α:=ℝ) (pairLoss k E₁ E₂))]

end Stability

end
end Flagship.Containers.Routing.Transversal
