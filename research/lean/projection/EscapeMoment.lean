import CoreAddresses

/-!
# Tensorizing the penalty for missing a dense list of unlisted labels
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


variable {β : ℝ}

omit [DecidableEq I] in
theorem row_fraction [Fintype X] (D : Finset (I × X)) (hc : 0 < Fintype.card X)
    (hd : β * Fintype.card I * Fintype.card X ≤ D.card) :
    β * Fintype.card I ≤ ∑ i, Side.portion (rows D i) := by
  unfold Side.portion size
  have hp : 0 < (Fintype.card X:ℝ) := by exact_mod_cast hc
  rwa [← sum_div,rows_card,le_div_iff₀ hp]

omit [DecidableEq I] in
theorem moment_exponent [Fintype X] (D : Finset (I × X)) (hc : 0 < Fintype.card X)
    (hd : β * Fintype.card I * Fintype.card X ≤ D.card) (w : ℕ) :
    (∏ i, Real.exp (6-Side.portion (rows D i)/2*w)) ≤
      Real.exp (6*Fintype.card I-β*Fintype.card I*w/2) := by
  rw [← Real.exp_sum,Real.exp_le_exp,sum_sub_distrib,← sum_mul,← sum_div,
    sum_const,card_univ,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (row_fraction D hc hd) (Nat.cast_nonneg (α:=ℝ) w)]

theorem total_penalty (h : Shape k d w k)
    (D : Finset (I × Core k d (choices d k))) (hc : 0 < Fintype.card (Core k d (choices d k)))
    (hd : β * Fintype.card I * Fintype.card (Core k d (choices d k)) ≤ D.card) :
    let Ω := world I k d (choices d k) w (copies d k)
    ∑ x ∈ Ω, measure x * ∏ i, penalty (rows D i) (x i) ≤
      Real.exp (6*Fintype.card I-β*Fintype.card I*w/2)*Robust.mass measure Ω := by
  dsimp only
  rw [total_product]
  let F := fun (i : I) (m : Mode k d (choices d k) w (copies d k)) =>
    fee m * penalty (rows D i) m
  let U := modes k d (choices d k) w (copies d k)
  have he : ∑ x ∈ world I k d (choices d k) w (copies d k),
      measure x * ∏ i, penalty (rows D i) (x i) =
      ∏ i, ∑ m ∈ U, F i m := by
    rw [prod_univ_sum]
    simp only [world,copiesOf,F,prod_mul_distrib,measure,U]
  rw [he]
  have he' := prod_le_prod (s:=univ)
    (fun i _ => sum_nonneg fun m _ => mul_nonneg (fee_nn _) (Real.exp_pos _).le)
    (fun i _ => penalty_moment h (rows D i))
  rw [prod_mul_distrib] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right (moment_exponent D hc hd w)
    (prod_nonneg fun _ _ => mass_nn fee_nn _))

theorem outside_exponent (L : Finset (Finset (I × Var k d g w l))) (x : Sample I k d g w l) :
    Real.exp (-((outside (slots x) (wire x) L).card:ℝ)) =
      ∏ i, penalty (rows (unlisted L) i) (x i) := by
  simp only [outside_eq,tagged_card,← sum_neg_distrib,Real.exp_sum,penalty]

end
end Robust.Explicit
