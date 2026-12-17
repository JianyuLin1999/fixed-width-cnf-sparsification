import BlockDimensions

/-!
# Space used by the state copies
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

namespace Shape
variable (h : Shape r d w k)
include h

theorem hc : Fintype.card (Hidden r d w) ≤ fieldSize d ^ 4 := by
  obtain ⟨h₁,_,h₂,h₃⟩ := h.big
  rw [hidden_card]
  refine le_trans (Nat.add_le_add (Nat.le_of_succ_le h₂) (Nat.mul_le_mul_right _ h₃)) ?_
  have := Nat.le_self_pow (by decide : 3 ≠ 0) (fieldSize d)
  linarith only [this,Nat.mul_le_mul_right (fieldSize d^3) h₁]

theorem sc : Fintype.card (State r d w) ≤ fieldSize d ^ (4*k+1) := by
  obtain ⟨h₁,_,h₂,h₃⟩ := h.big
  rw [state_card,pow_succ _ (4*k)]
  have h₄ := h.kp
  have h₅ := h.width
  have h₆ : w * Fintype.card (Tag r d) ≤ fieldSize d ^ (4*k) := by
    refine le_trans (Nat.mul_le_mul (Nat.le_of_succ_le h₂) (tags_le _ _)) ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (field_pos _) (by omega)
  have h₇ : r * fieldSize d^2 * (w+1) ≤ fieldSize d ^ (4*k) := by
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₃) h₂) ?_
    rw [← pow_succ',← pow_succ]
    exact Nat.pow_le_pow_right (field_pos _) (by omega)
  refine (Nat.add_le_add h₆ h₇).trans ?_
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

theorem state_fits :
    Fintype.card (State r d w) * copies d k ≤ height d k := by
  have hk := h.kp
  refine le_trans (Nat.mul_le_mul_right _ h.sc) ?_
  rw [copies,← pow_add,height]
  exact Nat.pow_le_pow_right (field_pos _) (by omega)

theorem visible :
    Fintype.card (Var r d (choices d k) w (copies d k)) ≤ (r+1)*height d k := by
  rw [var_card,mul_assoc,← height_eq,add_mul,one_mul,add_comm]
  exact Nat.add_le_add_left h.state_fits _

theorem visible_ge :
    height d k ≤ Fintype.card (Var r d (choices d k) w (copies d k)) := by
  rw [var_card,mul_assoc,← height_eq]
  exact le_trans (Nat.le_mul_of_pos_left _ h.rpos) (Nat.le_add_left _ _)

theorem bits : (r+1)*height d k ≤ 2^(fieldSize d^3) := by
  have hu := Nat.lt_two_pow_self (n:=d)
  obtain ⟨ha,hb⟩ := h.dp
  have h₁ := h.width
  have h₂ : r+1 ≤ fieldSize d := by unfold fieldSize; omega
  refine le_trans (Nat.mul_le_mul_right _ h₂) ?_
  rw [height,← pow_succ',fieldSize,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans (Nat.mul_le_mul (Nat.le_of_lt hu) (by omega : 16*k+2+1 ≤ 2^d)) ?_
  rw [← pow_two]
  exact Nat.pow_le_pow_right (by positivity) (by decide)

theorem bitV :
    Fintype.card (Var r d (choices d k) w (copies d k)) ≤ 2^(fieldSize d^3) :=
  h.visible.trans h.bits

theorem bitS : Fintype.card (State r d w) ≤ 2^(fieldSize d^3) :=
  (Nat.le_mul_of_pos_right _ (copies_pos d k)).trans (h.state_fits.trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos r)).trans h.bits))

theorem bitG : choices d k + 1 ≤ 2^(fieldSize d^3) := by
  refine le_trans ?_ h.bits
  have h₁ := le_trans (Nat.le_mul_of_pos_left (choices d k) (pow_pos (field_pos d) 2))
    (le_of_eq (height_eq d k).symm)
  rw [add_mul,one_mul]
  exact Nat.add_le_add (h₁.trans (Nat.le_mul_of_pos_left _ h.rpos)) (height_pos _ _)

end Shape

end
end Robust.Design
