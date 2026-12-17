import EncodingSpace

/-!
# Exponential suppression of incomplete local assignments
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

theorem fits_budget {H U : ℕ} (hu : 16 ≤ U) (hk : k+1 ≤ U) (hw : w+1 ≤ U)
    (hH : H ≤ U^4) :
    excess (U^3) H k + 1 + loss w + H ≤ U^8 := by
  have h₁ := Nat.le_of_succ_le hk
  have h₂ := Nat.le_of_succ_le hw
  unfold excess loss
  have he : 1 ≤ U^7 := one_le_pow₀ (by omega)
  have hu' : 0 < U := by omega
  have h₃ := Nat.pow_le_pow_right hu' (by decide : 4 ≤ 7)
  have h₄ := Nat.le_self_pow (by decide : 7 ≠ 0) U
  have h₅ := Nat.pow_le_pow_right hu' (by decide : 2 ≤ 7)
  linarith only [hH,h₁,h₂,Nat.mul_le_mul_left (U^3) hH,Nat.mul_le_mul_left (U^3) h₁,
    Nat.pow_le_pow_left h₂ 2,he,h₃,h₄,h₅,Nat.mul_le_mul_right (U^7) hu]

namespace Shape
variable (h : Shape r d w k)
include h

theorem assured :
    excess (fieldSize d^3) (Fintype.card (Hidden r d w)) k + 1 + loss w +
      Fintype.card (Hidden r d w) ≤ copies d k := by
  obtain ⟨a,b,c,_⟩ := h.big
  refine (fits_budget a b c h.hc).trans ?_
  have := h.kp
  exact Nat.pow_le_pow_right (field_pos _) (by omega)

theorem small_loss :
    ((spoiled r d (choices d k) w (copies d k) k).card:ℝ) ≤
      (flags r d w (copies d k)).card*damage w := by
  have hv := (height_pos d k).trans_le h.visible_ge
  have hs := Typical.Coding.alphabet _ k hv
  have hn : Fintype.card (Pool r d) ≤ Fintype.card (Hidden r d w) := by
    rw [pool_card,hidden_card]
    omega
  apply from_bits
  rw [flags_card]
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card (spoiled_sub h.rpos)).trans
    (card_union_le _ _))) ?_
  rw [Flagship.Projected.card_small,card_univ]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (damaged_count _ _ _ _ _) hs))
    (clipped h.assured h.hp h.bitS h.bitV h.bitG hn)

theorem real :
    Realization (device r d (choices d k) w (copies d k) k) w (flags r d w (copies d k)).card :=
  realize h.rpos (plans_nonempty h.fit (by have := h.slots; omega))
    (choices_pos _ _) (copies_pos _ _) h.small_loss

end Shape

end
end Robust.Design
