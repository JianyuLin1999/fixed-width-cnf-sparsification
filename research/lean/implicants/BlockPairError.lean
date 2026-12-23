import BlockTwoChance
import BlockPairValue

/-!
# A uniform upper estimate on the loss for two clauses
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

theorem half_square (hk : 2 ≤ k) (hj : j ≤ k) : 2 * ((j+1) * (k-j)) ≤ k^2 := by
  by_cases h : k = 2
  · subst k
    interval_cases j <;> norm_num
  have h₂ : 3 ≤ k := by omega
  have h₃ : j + 1 + (k-j) = k+1 := by omega
  have hy : 4 * ((j+1) * (k-j)) ≤ (k+1)^2 := by
    have ht : (k+1)^2 = (j+1 + (k-j))^2 := congrArg (·^2) h₃.symm
    rw [ht]
    rcases le_total (j+1) (k-j) with ha|ha <;> nlinarith only [ha]
  nlinarith

theorem lost_le (hk : 2 ≤ k) (h₁ : E₁.card = k) (h₂ : E₂.card = k) :
    2 * pairLoss k E₁ E₂ ≤ k^2 := by
  have ha : (E₁ \ E₂).card + (E₁ ∩ E₂).card = k := (card_sdiff_add_card_inter ..).trans h₁
  have hh : oppositeCount E₁ E₂ ≤ (E₁ \ E₂).card := card_filter_le _ _
  rw [both_full h₁ h₂]
  apply le_trans _ (half_square hk (show (E₁ ∩ E₂).card ≤ k by omega))
  rw [add_mul,one_mul]
  omega

theorem end_segment (hj : j ≤ k) :
    (1/2:ℝ)^(k-j) ≤ (1/2:ℝ)^k + j * scalar k := by
  have hx : (((k-j:ℕ):ℝ) * scalar k) ≤ 1 - (1/2:ℝ)^(k-j) := by
    rcases Nat.eq_zero_or_pos (k-j) with h|h
    · simp [h]
    rw [←by_size (k-j)]
    exact mul_le_mul_of_nonneg_left (smaller h (Nat.sub_le ..)) (Nat.cast_nonneg _)
  rw [Nat.cast_sub hj] at hx
  linarith only [hx,by_size k]

theorem bound_pair (he : coherent E₁) (hf : coherent E₂)
    (hw : E₁ ⊆ literals W) (hw' : E₂ ⊆ literals W)
    (h₁ : E₁.card = k) (h₂ : E₂.card = k) :
    probSat {E₁,E₂} W (fun _ => 1/2) ≤
      primeWeight k {E₁,E₂} W + pairLoss k E₁ E₂ * scalar k^2 := by
  have h := ie E₁ E₂ W
  rw [dark_clause he hw,dark_clause hf hw',h₁,h₂] at h
  have ht := dark_any (union_subset hw hw')
  have hs := (card_le_card (show E₁ ∩ E₂ ⊆ E₁ from inter_subset_left)).trans h₁.le
  have hu : (E₁ ∪ E₂).card = k + (k - (E₁ ∩ E₂).card) := by
    have := card_union_add_card_inter E₁ E₂
    omega
  rw [hu,pow_add] at ht
  rw [exact_price he hf hw hw' h₁ h₂]
  linarith only [h,ht,mul_le_mul_of_nonneg_left (end_segment hs)
    (by positivity : 0 ≤ (1/2:ℝ)^k)]

end Stability

end
end Flagship.Containers.Routing.Transversal
