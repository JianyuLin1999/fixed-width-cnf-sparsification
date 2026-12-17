import TableMoment

/-!
# An ordered-pair correction for overlapping updates
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}


open Color

theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;>simp [h]

theorem small_flag (P : Prop) : flag P ≤ 1 := by unfold flag;split <;>norm_num

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · rw [yes hp,yes (h hp)]
  rw [no hp];exact flag_nn _

theorem flag_ext {P Q : Prop} (h : P ↔ Q) : flag P = flag Q := congrArg flag (propext h)

theorem union_charge [Fintype I] [DecidableEq I] (P : I → Prop) (Q : Prop) :
    (∑ i, flag (P i)*flag Q) - (∑ i, ∑ j ∈ univ.erase i, flag (P i)*flag (P j)) ≤
    flag (∃ i, P i) * flag Q := by
  let M := ∑ i, flag (P i)
  have h : (∑ i, ∑ j ∈ univ.erase i, flag (P i)*flag (P j)) = M*M-M := by
    unfold M
    rw [sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum,←add_sum_erase _ _ hi,flag_sq,add_sub_cancel_left]
  rw [h,←sum_mul]
  change M * flag Q - _ ≤ _
  by_cases he : ∃ i, P i
  · have hm : 1 ≤ M := by
      obtain ⟨i,hi⟩ := he
      exact (yes hi).symm.trans_le (single_le_sum (f:=fun j => flag (P j))
        (fun _ _ => flag_nn _) (mem_univ i))
    rw [yes he,one_mul]
    nlinarith [small_flag Q]
  have hm : M = 0 := sum_eq_zero fun i _ => no (fun h => he ⟨i,h⟩)
  rw [no he,hm]
  norm_num

variable [Fintype X] [Fintype I] [DecidableEq I] [DecidableEq X]

def earn (S : I → Finset X) (x : X → Color) (D : Finset I) :=
  ∑ v, flag (v ∈ D.biUnion S) * flag (x v = red)

omit [Fintype I] [DecidableEq I] in
theorem earned (S : I → Finset X) (x : X → Color) (D : Finset I) :
    earn S x D = fresh (D.biUnion S) x := by
  unfold earn fresh
  conv_lhs => arg 2;ext v;lhs;unfold flag
  simp only [ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]

omit [Fintype I] [DecidableEq I] in
theorem coin_total (S : Finset X) (x : X → Color) :
    (∑ v, flag (v ∈ S) * flag (x v = red)) = fresh S x := by
  unfold fresh
  conv_lhs => arg 2;ext v;lhs;unfold flag
  simp only [ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]

theorem charge (S : I → Finset X) (x : X → Color) (D : Finset I) :
    (∑ i, flag (i ∈ D)*fresh (S i) x) -
    (∑ i, ∑ j ∈ univ.erase i, (flag (i ∈ D)*flag (j ∈ D))*↑(S i ∩ S j).card) ≤
    earn S x D := by
  have h : ∀ v : X, flag (v ∈ D.biUnion S) = flag (∃ i, i ∈ D ∧ v ∈ S i) :=
    fun _ => flag_ext mem_biUnion
  have hc : ∀ i j, ((S i ∩ S j).card:ℝ) = ∑ v, flag (v ∈ S i) * flag (v ∈ S j) := by
    intro i j
    simp_rw [←flag_and,←mem_inter, sum_flags]
    congr 2
    ext; simp
  have hh := sum_le_sum (s:=univ) (fun v _ =>
    union_charge (fun i => i ∈ D ∧ v ∈ S i) (x v = red))
  unfold earn
  simp_rw [h]
  refine le_trans ?_ hh
  rw [sum_sub_distrib,sum_comm]
  apply sub_le_sub
  · apply sum_le_sum
    intro i _
    rw [←coin_total,mul_sum]
    exact sum_le_sum fun v _ => le_of_eq (by rw [flag_and,mul_assoc])
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [hc,mul_sum]
  exact sum_le_sum fun v _ => le_of_eq (by rw [flag_and,flag_and];ring)

end
end Typical.Boxes
