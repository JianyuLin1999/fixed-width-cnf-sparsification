import BoxOverlap

/-!
# Exponential moments with a distinguished successful slot
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]


open Real
namespace Law

variable (μ : Law X) (P : X → Prop)

theorem mexp (hp : μ.E (fun x => flag (P x)) = p) :
    μ.E (fun x => exp (L*flag (P x))) ≤ exp (p*exp L) := by
  have h : ∀ x, exp (L*flag (P x)) ≤ 1 + exp L * flag (P x) := by
    intro x
    by_cases hx : P x <;> simp [hx]
  apply (μ.mono h).trans
  rw [plus,const,Law.mul,hp,mul_comm,add_comm]
  exact add_one_le_exp _

variable [DecidableEq I]

theorem card_exp (hp : μ.E (fun x => flag (P x)) = p) [DecidablePred P] :
    (μ.iid I).E (fun x => exp (L*↑((univ.filter (fun j => P (x j))).card))) ≤
      exp (Fintype.card I * (p*exp L)) := by
  conv_lhs =>
    arg 2
    ext x
    rw [←sum_flags univ (fun j => P (x j)),mul_sum,exp_sum]
  rw [μ.same _ (fun x => exp (L * flag (P x))),card_univ,exp_nat_mul]
  exact pow_le_pow_left₀ (μ.pos (fun _ => (exp_pos _).le)) (μ.mexp P hp) _

theorem bump_exp (hp : μ.E (fun x => flag (P x)) = p) [DecidablePred P] :
    (μ.iid I).E (fun x => bump L (univ.filter (fun j => P (x j))).card) ≤
      (Fintype.card I:ℝ)*p * exp (Fintype.card I * (p*exp L)) := by
  let f := fun (j : I) i y => if i = j then flag (P y) else exp (L*flag (P y))
  have he : ∀ x : I → X, bump L (univ.filter (fun j => P (x j))).card =
      ∑ j : I, ∏ i : I, f j i (x i) := by
    intro x
    rw [bump,←sum_flags univ (fun j => P (x j)),sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [←prod_erase_mul _ _ hj,←add_sum_erase _ _ hj]
    by_cases hj' : P (x j)
    · simp only [hj',yes,add_sub_cancel_left,mul_sum,exp_sum,f,if_true,one_mul,mul_one]
      exact prod_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]
    simp [hj',f]
  simp_rw [he]
  rw [Law.sum _ _ (fun j (x:I → X) => ∏ i : I, f j i (x i))]
  have hn := hp ▸ μ.pos (fun x => flag_nn (P x))
  trans ∑ _j : I, p * exp (Fintype.card I * (p*exp L))
  · refine sum_le_sum (fun j hj => ?_)
    unfold iid
    rw [factors (fun _ => μ) (f j),←prod_erase_mul _ _ hj]
    simp only [f,ite_true,hp]
    rw [mul_comm _ p]
    apply mul_le_mul_of_nonneg_left _ hn
    have hd : (↑(univ.erase j).card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ _
    apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd
      (mul_nonneg hn (exp_pos L).le)))
    rw [exp_nat_mul,←prod_const]
    refine prod_le_prod (fun i _ => μ.pos ?_) (fun i hi => ?_)
    · intro y
      split
      · exact flag_nn _
      exact (exp_pos _).le
    simp only [if_neg (mem_erase.mp hi).1]
    exact μ.mexp P hp
  simp [mul_assoc]

theorem flat_same [Nonempty X] {i j : I} (h : i ≠ j) :
    ((flat X).iid I).E (fun f => flag (f i = f j)) = (Fintype.card X:ℝ)⁻¹ := by
  have hd : ∀ x y : X, flag (x = y) = ∑ v, flag (x = v)*flag (y = v) := by
    intro x y
    simp [flag]
  have h1 : ∀ v : X, (flat X).E (fun x => flag (x = v)) = (Fintype.card X:ℝ)⁻¹ := by
    intro v
    simp [E,flat,flag]
  conv_lhs => arg 2;ext f;rw [hd]
  rw [Law.sum _ _ (fun v (f : I → X) => flag (f i = v)*flag (f j = v))]
  unfold iid
  conv_lhs => arg 2;ext v;rw [two (fun _ => flat X) h (fun x => flag (x = v)) (fun y => flag (y = v)),h1]
  simp [Fintype.card_ne_zero]

end Law

end
end Typical.Boxes
