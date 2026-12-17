import StructuralClauses

/-!
# Relative cost of the consistency checks, including every exact-width extension
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


def overhead (k : ℕ) := 2*(k+1)^k*4^k

theorem sub_power {U A N B j : ℕ} (hj : j ≤ k) (ha : U*A ≤ B^j) (hn : N ≤ B) :
    U*(A*N^(k-j)) ≤ B^k := by
  rw [← mul_assoc]
  refine (Nat.mul_le_mul ha (Nat.pow_le_pow_left hn _)).trans ?_
  rw [← pow_add,Nat.add_sub_of_le hj]

theorem state_factor (h : Shape k d w k) :
    fieldSize d * (Fintype.card (State k d w) * copies d k) ≤
      ((k+1)*height d k)^1 := by
  rw [pow_one]
  have hp := h.kp
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.sc))
  rw [copies,← pow_add,← pow_succ',height]
  exact Nat.pow_le_pow_right (field_pos _) (by omega)

theorem pair_factor (k d : ℕ) :
    fieldSize d * (Fintype.card (Pool k d) * (choices d k * choices d k)) ≤
      ((k+1)*height d k)^2 := by
  rw [pool_card,height_eq,mul_pow]
  have hk : k ≤ (k+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hu : fieldSize d^3 ≤ fieldSize d^4 := Nat.pow_le_pow_right (field_pos _) (by decide)
  linarith only [Nat.mul_le_mul_right (choices d k^2) (Nat.mul_le_mul hk hu)]

theorem small_check (hk : 2 ≤ k) (h : Shape k d w k) :
    fieldSize d * (forbidden k (bases k d (choices d k) w (copies d k) k)).card ≤
      overhead k * Fintype.card (Core k d (choices d k)) := by
  have hm := Nat.mul_le_mul_left (fieldSize d)
    (check_count (k:=k) (g:=choices d k) (w:=w) (d:=d) (l:=copies d k))
  rw [mul_add] at hm
  refine hm.trans ((Nat.add_le_add (sub_power (by omega) (state_factor h) h.visible)
    (sub_power hk (pair_factor k d) h.visible)).trans ?_)
  have hd : 1 ≤ d := by have := h.dp; omega
  rw [← two_mul,mul_pow,overhead,← mul_assoc,mul_assoc _ (4^k)]
  exact Nat.mul_le_mul_left _ (cores_ge k k hd)

theorem input_size (hk : 2 ≤ k) (h : Shape k d w k)
    (I : Type) [Fintype I] [DecidableEq I] :
    fieldSize d * (forbidden k (layer I (solutions k d (choices d k) w (copies d k)))).card ≤
      (fieldSize d + overhead k) * (Fintype.card I * Fintype.card (Core k d (choices d k))) := by
  have he := copies_layer I (solutions k d (choices d k) w (copies d k)) (solution_uniform hk)
  refine (Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ clause_count))).trans ?_
  rw [mul_left_comm (fieldSize d),mul_left_comm (fieldSize d + overhead k),
    mul_add,add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (small_check hk h) _)

end
end Robust.Explicit
