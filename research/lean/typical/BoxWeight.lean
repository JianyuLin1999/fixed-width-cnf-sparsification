import BoxColor

/-!
# Sharp first moment and overlap penalty for the tilted box score
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]


open Color Real

def fresh (S : Finset I) (x : I → Color) := ∑ i ∈ S, flag (x i = red)

def good (S : Finset I) (x : I → Color) := ∀ i ∈ S, x i ≠ white

namespace State
variable (t : State) (S T : Finset I) (x : I → Color) (η : ℝ)

def score (x : I → Color) :=
  (∏ i ∈ S, t.w (x i)) * flag (fresh S x ≤ (t.θ+η)*S.card)

omit [Fintype I] in
theorem snn : 0 ≤ t.score S η x :=
  mul_nonneg (prod_nonneg (fun _ _ => t.wnn _)) (flag_nn _)

omit [Fintype I] in
theorem faithful (h : 0 < t.score S η x) : good S x := by
  intro i hi he
  have hw := prod_eq_zero (s:=S) (f:=fun i => t.w (x i)) hi (by simp [he,w])
  simp [score,hw] at h

omit [Fintype I] in
theorem sprod : t.score S η x ≤ ∏ i ∈ S, t.w (x i) := by
  unfold score
  exact mul_le_of_le_one_right (prod_nonneg (fun _ _ => t.wnn _))
    (by unfold flag;split <;>norm_num)

omit [Fintype I] in
theorem smax : t.score S η x ≤ exp (t.rate*((t.θ+η)*S.card)) := by
  by_cases h : fresh S x ≤ (t.θ+η)*S.card
  · refine (t.sprod S x η).trans ?_
    apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h t.lpos.le))
    rw [fresh,mul_sum,exp_sum]
    apply prod_le_prod (fun _ _ => t.wnn _)
    intro i _
    cases x i <;>simp [w]
  simp [score,h,(exp_pos _).le]

variable [DecidableEq I]

theorem smean : (t.colors.iid I).E (t.score S η) ≤ 1 := by
  apply le_trans ((t.colors.iid I).mono (fun x => t.sprod S x η))
  rw [Law.same,t.norm,one_pow]

theorem spay (hp : 0 < η) (hs : 1 ≤ η^3 * S.card) :
    (t.θ-η) * S.card ≤ (t.colors.iid I).E (fun x => t.score S η x * fresh S x) := by
  simp only [score,mul_assoc]
  rw [t.colors.change S t.w t.wnn t.norm (fun x => flag _ * fresh S x)]
  apply Law.tail_loss _ S (fun z => z = red) _ hp hs
  intro i hi
  simp only [hi,if_true]
  exact t.tilted

theorem twins : (t.colors.iid I).E (fun x => t.score S η x * t.score S η x)
    ≤ exp (t.rate*((t.θ+η)*S.card)) := by
  refine le_trans ((t.colors.iid I).mono (fun x =>
    mul_le_mul_of_nonneg_left (t.smax S x η) (t.snn S x η))) ?_
  rw [Law.mul']
  exact mul_le_of_le_one_left (exp_pos _).le (t.smean S η)

theorem coupled : (t.colors.iid I).E (fun x => t.score S η x * t.score T η x)
    ≤ exp (t.rate*(S ∩ T).card) := by
  calc
    _ ≤ (t.colors.iid I).E (fun x => (∏ i ∈ S ∪ T, t.w (x i)) * exp (t.rate*(S ∩ T).card)) := by
      refine Law.mono _ fun x => ?_
      apply le_trans (mul_le_mul (t.sprod S x η) (t.sprod T x η) (t.snn T x η)
        (prod_nonneg (fun _ _ => t.wnn _)))
      rw [←prod_union_inter]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => t.wnn _))
      have h := prod_le_prod (s:=S ∩ T) (f:=fun i => t.w (x i)) (g:=fun _ => exp t.rate)
        (fun _ _ => t.wnn _) (fun _ _ => t.wle _)
      rw [prod_const,←exp_nat_mul,mul_comm] at h
      exact h
    _ = _ := by rw [Law.mul',Law.same,t.norm,one_pow,one_mul]

end State

end
end Typical.Boxes
