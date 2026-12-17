import WideGraph
import Probes

/-!
# A pruned binary tree for disjoint neighborhood deletions

Only a bounded number of right-neighborhood deletions are possible.
Pascal's recurrence counts terminal records without an encoding map.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {L R : Type} {G : Matrix L R} {θ z : ℝ} {U A : Finset L} {V Z : Finset R}

def hits {S : Type} (A U : Finset S) := ((A ∩ U).card:ℝ)

theorem hits_nn {S : Type} (A U : Finset S) : 0 ≤ hits A U := Nat.cast_nonneg _

theorem hits_add {S : Type} (A U : Finset S) {a : S} (ha : a ∉ U) :
    hits A (insert a U) = hits A U + if a ∈ A then 1 else 0 := by
  unfold hits
  by_cases h : a ∈ A
  · have ht : A ∩ insert a U = insert a (A ∩ U) := by
      ext x
      simp only [mem_inter,mem_insert]
      grind
    rw [ht,card_insert_of_notMem (by simp [ha]),Nat.cast_add,Nat.cast_one,if_pos h]
  rw [if_neg h,add_zero]
  congr 2
  ext x
  simp only [mem_inter,mem_insert]
  grind

theorem hits_union {S : Type} (A U V : Finset S) :
    hits A (U ∪ V) ≤ hits A U + hits A V := by
  unfold hits
  rw [inter_union_distrib_left]
  exact_mod_cast card_union_le _ _

def loss (G : Matrix L R) (A U : Finset L) (Z : Finset R) : ℝ :=
  ((conflict G (A \ U) Z).card:ℝ)

theorem loss_nn (G : Matrix L R) (A U : Finset L) (Z : Finset R) :
    0 ≤ loss G A U Z := Nat.cast_nonneg _

theorem loss_decreases (G : Matrix L R) (A U : Finset L) (Z : Finset R) (a : L) :
    loss G A (insert a U) Z ≤ loss G A U Z := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  simp only [mem_conflict,mem_sdiff,mem_insert] at *
  tauto

theorem loss_change (G : Matrix L R) (Z : Finset R) {a : L} (ha : a ∉ U) (ha' : a ∈ A) :
    loss G A U Z = loss G A (insert a U) Z + hits Z (rows G a) := by
  have hh : A \ U = insert a (A \ insert a U) := by
    ext b
    simp only [mem_insert,mem_sdiff]
    grind
  rw [loss,loss,conflict_rows,conflict_rows,hh,sum_insert (by simp),Nat.cast_add,
    hits,inter_comm Z,add_comm]

theorem loss_pay (G : Matrix L R) (Z V : Finset R) {a : L} (ha : a ∉ U) (ha' : a ∈ A)
    (hz : z ≤ (rows G a \ V).card) (hθ : 0 ≤ θ)
    (he : θ*(rows G a \ V).card < hits Z (rows G a \ V)) :
    θ*z + loss G A (insert a U) Z ≤ loss G A U Z := by
  rw [loss_change G Z ha ha',add_comm]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left hz hθ).trans (he.le.trans ?_)
  exact Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl sdiff_subset))

theorem volume_step (l q : ℕ) :
    Typical.volume (l+1) (q+1) = Typical.volume l (q+1) + Typical.volume l q := by
  unfold Typical.volume
  rw [sum_range_succ',sum_range_succ' (f:=fun i => l.choose i) (n:=q+1)]
  simp only [Nat.choose_succ_succ,sum_add_distrib,Nat.choose_zero_right,Nat.succ_eq_add_one]
  omega

end
end Robust
