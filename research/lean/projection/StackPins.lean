import CoverPoints

/-!
# Product estimate for pinning an arbitrary family of physical points
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

variable [Fintype I] [DecidableEq I]


theorem total_product (I : Type) [Fintype I] [DecidableEq I] (k d g w l : ℕ) :
    Robust.mass measure (world I k d g w l) =
      ∏ _i : I, Robust.mass fee (modes k d g w l) := by
  rw [Robust.mass,Robust.mass,prod_univ_sum]
  rfl

theorem pinned_product (Q : Finset (I × Var k d g w l)) :
    Robust.mass measure ((world I k d g w l).filter fun x => Q ⊆ present x) =
      ∏ i, ∑ m ∈ modes k d g w l, if rows Q i ⊆ sites m then fee m else 0 := by
  rw [Robust.mass,sum_filter,prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  have hh : Q ⊆ present x ↔ ∀ i, rows Q i ⊆ sites (x i) := by
    simp only [subset_iff,present,Prod.forall,tagged_mem,row_mem]
  simp only [Fintype.prod_ite_zero,hh,measure]

omit [DecidableEq I] in
theorem exponent_rows (Q : Finset (I × V)) (b : ℝ) :
    b^Q.card = ∏ i, b^(rows Q i).card := by
  have he := rows_card Q
  rw [← Nat.cast_sum] at he
  rw [prod_pow_eq_pow_sum, Nat.cast_inj.mp he]

theorem stack_pins {q : ℝ} (hq : q^2 * g = 1)
    (Q : Finset (I × Var k d g w l)) :
    Robust.mass measure ((world I k d g w l).filter fun x => Q ⊆ present x) ≤
      (q^Q.card)^2 * Robust.mass measure (world I k d g w l) := by
  have hh :
      (g:ℝ)^Q.card * Robust.mass measure ((world I k d g w l).filter fun x => Q ⊆ present x) ≤
      Robust.mass measure (world I k d g w l) := by
    rw [pinned_product,total_product,exponent_rows,← prod_mul_distrib]
    refine prod_le_prod (fun i _ => mul_nonneg (by positivity) ?_) (fun i _ => local_pins _)
    refine sum_nonneg fun x _ => ?_
    split
    · exact fee_nn _
    exact le_rfl
  have h := mul_le_mul_of_nonneg_left hh (sq_nonneg (q^Q.card))
  rwa [← mul_assoc,← pow_mul,mul_comm Q.card,pow_mul,← mul_pow,hq,one_pow,one_mul,
    ← pow_mul,mul_comm 2,pow_mul] at h

end
end Robust.Explicit
