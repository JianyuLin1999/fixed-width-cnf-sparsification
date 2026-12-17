import LiveWeight

/-!
# Inserting disjoint sets of smaller remainders into the union polynomial
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


theorem split_sum (q : V → ℝ) (Y : Finset V) (a t : ℝ) :
    ∑ F ∈ Y.powerset, monomial q t F * monomial q a (Y \ F) =
      monomial q (a+t) Y := by
  unfold monomial
  rw [← prod_add, add_comm a]
  exact prod_congr rfl fun v _ => (add_mul t a (q v)).symm

theorem merge_sum (H : Graph V) (r : ℕ) (hq : ∀ v, 0 ≤ q v) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∑ X ∈ hull H, monomial q a X * book (small H r X) q t ≤ book H q (a+t) := by
  unfold book
  simp_rw [mul_sum]
  refine (push (B := hull H) (M := fun Y => Y.powerset)
    (g := fun Y F => monomial q t F * monomial q a (Y \ F)) ?_ ?_ ?_).trans_eq ?_
  · exact fun X hx F hf => ⟨(merge_live hx hf).1,(merge_live hx hf).2,
      mem_powerset.mpr subset_union_right⟩
  · exact fun _ _ _ _ => mul_nonneg (mono_nn hq ht _) (mono_nn hq ha _)
  · intro X hx F hf
    rw [union_sdiff_cancel_right (merge_live hx hf).1, mul_comm]
  · exact sum_congr rfl fun Y _ => split_sum q Y a t

omit [DecidableEq V] in
theorem pay_vertices (hq : ∀ v, 0 ≤ q v) (X : Finset V) :
    monomial q 4 X * Real.exp X.card ≤ monomial q 12 X := by
  rw [show Real.exp X.card = Real.exp 1 ^ X.card by rw [← Real.exp_nat_mul, mul_one]]
  unfold monomial
  rw [← prod_const (s := X) (b := Real.exp 1), ← prod_mul_distrib]
  exact prod_le_prod (fun v _ => mul_nonneg (mul_nonneg (by norm_num) (hq v))
    (Real.exp_pos _).le) fun v _ => by
      have hh := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
        (show 0 ≤ 4 * q v from mul_nonneg (by norm_num) (hq v))
      linarith

theorem cushion (H : Graph V) (r : ℕ) (hq : ∀ v, 0 ≤ q v) (ht : 0 ≤ t) :
    ∑ X ∈ hull H, monomial q 4 X *
       (Real.exp X.card * book (small H r X) q t) ≤ book H q (12+t) := by
  refine le_trans ?_ (merge_sum H r hq (by norm_num) ht)
  refine sum_le_sum fun X _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_vertices hq X)
    (le_trans zero_le_one (book_one hq ht _))

end
end Flagship.Containers.Fragments
