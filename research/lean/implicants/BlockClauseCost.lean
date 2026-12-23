import BlockClausePair

/-!
# Exact accounting for common and opposite literals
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

variable {U₁ U₂ R₀ : Finset (Lit V)}

def oppositeCount (E F : Finset (Lit V)) :=
  ((E \ F).filter fun l => negLit l ∈ F \ E).card

def pairLoss (k : ℕ) (E F : Finset (Lit V)) :=
  k^2 + oppositeCount E F - (k * (E ∩ F).card + (E \ F).card * (F \ E).card)

theorem partners_count (E F : Finset (Lit V)) :
    (∑ l ∈ E \ F, ((F \ E).erase (negLit l)).card) + oppositeCount E F =
      (E \ F).card * (F \ E).card := by
  unfold oppositeCount
  have ht : ((E \ F).filter fun l => negLit l ∈ F \ E).card =
      ∑ l ∈ E \ F, if negLit l ∈ F \ E then 1 else 0 := by
    rw [←sum_filter]
    simp
  rw [ht,←sum_add_distrib]
  refine Eq.trans ?_ (show (∑ _ ∈ E \ F, (F \ E).card) =
    (E \ F).card * (F \ E).card by rw [sum_const,smul_eq_mul])
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : negLit l ∈ F \ E
  · rw [if_pos hl,card_erase_add_one hl]
  rw [if_neg hl,erase_eq_of_notMem hl,add_zero]

theorem pair_loss (he : U₁.card ≤ k) (hf : U₂.card ≤ k) :
    (pairScreen he hf).loss = pairLoss k U₁ U₂ := by
  change k^2 - (k * (U₁ ∩ U₂).card +
    ∑ l ∈ U₁ \ (U₁ ∩ U₂), ((U₂ \ U₁).erase (negLit l)).card) = _
  rw [outside,pairLoss,←partners_count]
  omega

theorem both_full (he : U₁.card = k) (hf : U₂.card = k) :
    pairLoss k U₁ U₂ = (U₁ ∩ U₂).card * (k - (U₁ ∩ U₂).card) +
      oppositeCount U₁ U₂ := by
  have ha : (U₁ \ U₂).card + (U₁ ∩ U₂).card = k := (card_sdiff_add_card_inter ..).trans he
  have hb : (U₂ \ U₁).card + (U₁ ∩ U₂).card = k := by
    rw [inter_comm,card_sdiff_add_card_inter,hf]
  have hm : k - (U₁ ∩ U₂).card = (U₁ \ U₂).card := by omega
  have hn : (U₂ \ U₁).card = (U₁ \ U₂).card := by omega
  rw [pairLoss,hm,hn,←ha]
  exact Nat.sub_eq_of_eq_add (by ring)

end Stability

end
end Flagship.Containers.Routing.Transversal
