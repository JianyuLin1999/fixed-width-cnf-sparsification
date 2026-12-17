import BitLoss

/-!
# The number of visible coordinates and the density of the core alphabet
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

open Mixing
def dim (k w : ℕ) := 18*rank k w
def fieldSize (d : ℕ) : ℕ := 2^d
def copies (d k : ℕ) := fieldSize d ^ (8*k)
def choices (d k : ℕ) := fieldSize d ^ (16*k)
def height (d k : ℕ) := fieldSize d ^ (16*k+2)

structure Shape (r d w k : ℕ) : Prop where
  rpos : 0 < r
  width : r ≤ k
  slots : 5 ≤ w
  dim : dim k w ≤ d

theorem row_card (d : ℕ) : Fintype.card (Flagship.Dual.Row d) = fieldSize d ^ 2 := by
  unfold fieldSize
  have h := Flagship.Dual.card_Row d
  unfold Flagship.Dual.size at h
  exact_mod_cast h

theorem address_card (r d : ℕ) : Fintype.card (Address r d) = fieldSize d ^ (2*r) := by
  rw [pow_mul,← row_card]
  simp [Address]

theorem pool_card (r d : ℕ) : Fintype.card (Pool r d) = r * fieldSize d ^ 2 := by
  simp [Pool,fieldSize,pow_two]

theorem hidden_card (r d w : ℕ) :
    Fintype.card (Hidden r d w) = w + r * fieldSize d ^ 2 := by simp [Hidden,fieldSize,pow_two]

theorem state_card (r d w : ℕ) :
    Fintype.card (State r d w) =
      w*Fintype.card (Tag r d) + r*fieldSize d^2*(w+1) := by simp [State,fieldSize,pow_two]

theorem var_card (r d g w l : ℕ) :
    Fintype.card (Var r d g w l) = Fintype.card (State r d w) * l + r * fieldSize d ^ 2 * g := by
  simp [Var,fieldSize,pow_two]

theorem core_card (r d g : ℕ) :
    Fintype.card (Core r d g) = Fintype.card (Tag r d)*g^r := by simp [Core,Digit]

theorem tags_le (r d : ℕ) : Fintype.card (Tag r d) ≤ fieldSize d ^ (2*r) := by
  rw [← address_card,Fintype.card_coe]
  exact card_le_univ _

theorem cores_le (r d k : ℕ) : Fintype.card (Core r d (choices d k)) ≤ height d k ^ r := by
  rw [core_card,height,choices,← pow_mul,← pow_mul,add_mul,add_comm,pow_add]
  exact Nat.mul_le_mul_right _ (tags_le r d)

theorem cores_ge (r k : ℕ) (hd : 1 ≤ d) :
    height d k ^ r ≤ 4^r*Fintype.card (Core r d (choices d k)) := by
  have h := tag_bound hd r
  unfold size at h
  rw [address_card] at h
  have ht : fieldSize d ^ (2*r) ≤ 4^r*Fintype.card (Tag r d) := by exact_mod_cast h
  rw [core_card,height,choices,← pow_mul,← pow_mul,add_mul,add_comm,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ ht

theorem field_pos (d : ℕ) : 0 < fieldSize d := by unfold fieldSize; positivity
theorem choices_pos (d k : ℕ) : 0 < choices d k := pow_pos (field_pos _) _
theorem copies_pos (d k : ℕ) : 0 < copies d k := pow_pos (field_pos _) _
theorem height_pos (d k : ℕ) : 0 < height d k := pow_pos (field_pos _) _
theorem height_eq (d k : ℕ) : height d k = fieldSize d^2*choices d k := by
  rw [height,pow_add,mul_comm,choices]

namespace Shape
variable (h : Shape r d w k)
include h

theorem dp : 18*(k+1) ≤ d ∧ 18*(w+1) ≤ d := by
  constructor
  · exact le_trans (Nat.mul_le_mul_left 18 (Nat.le_mul_of_pos_right (k+1) (Nat.succ_pos w))) h.dim
  exact le_trans (Nat.mul_le_mul_left 18 (Nat.le_mul_of_pos_left (w+1) (Nat.succ_pos k))) h.dim

theorem fit : 18*rank r w ≤ d :=
  le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ h.width))) h.dim

theorem big : 16 ≤ fieldSize d ∧ k+1 ≤ fieldSize d ∧ w+1 ≤ fieldSize d ∧ r ≤ fieldSize d := by
  have hc := Nat.lt_two_pow_self (n:=d)
  obtain ⟨hk,hw⟩ := h.dp
  have hr := h.width
  unfold fieldSize
  omega

theorem hp : 1 ≤ Fintype.card (Hidden r d w) := by
  rw [hidden_card]
  have := h.slots
  omega

theorem kp : 0 < k := h.rpos.trans_le h.width
end Shape

end
end Robust.Design
