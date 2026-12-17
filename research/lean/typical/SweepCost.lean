import BoxStripe

/-!
# Expected cost of finishing all cells and a uniform cost per position
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


def debit (x : Picture J U) (q : ℝ) (i : J) (v : Grid J U) :=
  1 + flag (line x i v ∉ spares U q) * Fintype.card U

theorem touch_card (x : Picture J U) (q : ℝ) (i : J) (v : Grid J U) :
    ((touch x q i v).card:ℝ) ≤ debit x q i v := by
  unfold touch debit
  split
  · rename_i h
    simp [h]
  rename_i h
  rw [yes h,one_mul]
  exact (Nat.cast_le.mpr (card_image_le.trans (card_le_univ _))).trans
    (le_add_of_nonneg_left zero_le_one)

theorem mean_debit (i : J) (v : Grid J U) {t : State} (ht : t.p*exp 1 ≤ q/2)
    (hd : exp (-(q/2)*Fintype.card U) * Fintype.card U ≤ 1) :
    (prior J U t).E (fun x => debit x q i v) ≤ 2 := by
  unfold debit
  rw [Law.plus,Law.const,Law.mul']
  have he := mul_le_mul_of_nonneg_right (overflow i v ht) (Nat.cast_nonneg (α:=ℝ) (Fintype.card U))
  linarith

variable [Nonempty U]
theorem debit_sum (i : J) (q : ℝ) (x : Picture J U) :
    (sweep i q).law.E (fun a => (↑((sweep i q).play x a).card:ℝ)) ≤
      (Fintype.card U:ℝ)⁻¹ * ∑ v, debit x q i v := by
  rw [←sum_fiberwise univ (fun v => v i) (debit x q i),mul_sum,Law.E]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) (Fintype.card U)))
  apply le_trans (Nat.cast_le.mpr (card_biUnion_le (s:=univ.filter fun v => v i = a)
    (t:=touch x q i)))
  rw [Nat.cast_sum]
  exact sum_le_sum fun _ _ => touch_card _ _ _ _

theorem sweep_cost (i : J) {t : State} (ht : t.p*exp 1 ≤ q/2)
    (hd : exp (-(q/2)*Fintype.card U) * Fintype.card U ≤ 1) :
    (sweep (U:=U) i q).cost t ≤ (2/Fintype.card U)*slice J U := by
  apply le_trans ((prior J U t).mono (debit_sum i q))
  rw [Law.mul,Law.sum _ _ (fun v x => debit x q i v)]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ)
    (fun v _ => mean_debit i v ht hd)) (by positivity))
  rw [sum_const,card_univ,nsmul_eq_mul,grid_size]
  exact le_of_eq (by ring)

omit [Nonempty U] in
theorem sweep_book (hp : 0 < p) (ho : p ≤ 1) :
    ((atomBook U (p^2)).card:ℝ) ≤ exp (2*p*Fintype.card U) + Fintype.card U := by
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  exact add_le_add (spares_count hp ho) (Nat.cast_le.mpr (card_image_le.trans (card_le_univ _)))

end
end Typical.Boxes
