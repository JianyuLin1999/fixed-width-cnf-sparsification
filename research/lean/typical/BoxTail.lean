import TileSystem

/-!
# A multiplicative concentration bound for independent bounded tile costs
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
open Real
variable [DecidableEq I]

namespace Law
variable (μ : Law X)

def Pr (P : X → Prop) := μ.E (fun x => flag (P x))

theorem pr_nn (P : X → Prop) : 0 ≤ μ.Pr P := μ.pos fun _ => flag_nn _

theorem pr_le {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    μ.Pr P ≤ μ.Pr Q := μ.mono fun x => flag_mono (h x)

theorem pr_union (P Q : X → Prop) :
    μ.Pr (fun x => P x ∨ Q x) ≤ μ.Pr P + μ.Pr Q := by
  unfold Pr
  rw [←Law.plus]
  exact μ.mono fun x => by by_cases h : P x <;> by_cases h' : Q x <;> simp [h,h']

theorem pr_not (P : X → Prop) : μ.Pr (fun x => ¬P x) = 1 - μ.Pr P := by
  rw [eq_sub_iff_add_eq,Pr,Pr,←Law.plus]
  exact (μ.eq (g:=fun _ => 1) (fun x => by by_cases h : P x <;> simp [h])).trans (μ.const _)

theorem pr_fin (P : X → Prop) [DecidablePred P] :
    μ.Pr P = ∑ x ∈ univ.filter P, μ.mass x := by
  rw [sum_filter,Pr,E]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

theorem pr_all (s : Finset A) (P : A → X → Prop) :
    μ.Pr (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, μ.Pr (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [Pr]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    apply le_trans _ ((μ.pr_union _ _).trans (add_le_add (le_refl _) ih))
    apply μ.pr_le
    intro x hx
    simpa using hx

theorem small_mgf (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (ht : 0 < t) (ho : t ≤ 1) (he : μ.E f ≤ a) :
    μ.E (fun x => exp (t*f x)) ≤ exp ((t+t^2)*a) := by
  apply le_trans _ (add_one_le_exp _)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t+t^2))
    (le_refl _))
  rw [←Law.mul,←μ.const 1,←Law.plus]
  apply μ.mono
  intro x
  have hf := mul_nonneg ht.le (hn x)
  have hx := mul_le_of_le_one_right ht.le (hb x)
  have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (abs_le.mpr
    (show -1 ≤ t*f x ∧ t*f x ≤ 1 from ⟨by linarith,hx.trans ho⟩)))).2
  nlinarith [mul_le_mul_of_nonneg_right hx hf]

theorem exp_tail (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (ht : 0 < t) (ho : t ≤ 1) (he : μ.E f ≤ a) :
    (μ.iid I).Pr (fun x => (Fintype.card I:ℝ)*c < ∑ i, f (x i)) ≤
    exp (Fintype.card I * ((t+t^2)*a - t*c)) := by
  have hh : (μ.iid I).E (fun x => exp (t*∑ i, f (x i))) ≤
      exp (Fintype.card I * ((t+t^2)*a)) := by
    simp only [mul_sum,exp_sum]
    rw [same _ univ (fun x => exp (t*f x)),card_univ,exp_nat_mul]
    exact pow_le_pow_left₀ (μ.pos fun _ => (exp_pos _).le) (μ.small_mgf f hn hb ht ho he) _
  rw [mul_sub,exp_sub,le_div_iff₀ (exp_pos _),Pr,←Law.mul']
  refine le_trans (Law.mono _ ?_) hh
  intro x
  by_cases h : (Fintype.card I:ℝ)*c < ∑ i, f (x i)
  · rw [yes h,one_mul,exp_le_exp]
    linarith [mul_lt_mul_of_pos_left h ht]
  rw [no h,zero_mul]
  exact (exp_pos _).le
end Law

end
end Typical.Boxes
