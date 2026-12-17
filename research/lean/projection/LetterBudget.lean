import LetterCost

/-!
# A common normalization for both local moment tests
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g : ℕ} {D : Finset (Core r d g)}

def scale (r g w : ℕ) := (1+1/(w:ℝ))*size (Digit r g)

structure Room (r g w : ℕ) : Prop where
  many : 5 ≤ w
  positive : 0 < g
  fits : (w:ℝ) * Real.exp w * ((partials r g).card+(w:ℝ)) ≤ size (Digit r g)

theorem Room.wp (h : Room r g w) : 0 < w := lt_of_lt_of_le (by decide) h.many

theorem Room.digit_pos (h : Room r g w) : 0 < size (Digit r g) := by
  rw [digit_size]
  exact pow_pos (Nat.cast_pos.mpr h.positive) _

theorem Room.scale_pos (h : Room r g w) : 0 < scale r g w :=
  mul_pos (by positivity) h.digit_pos

theorem Room.scale_le (h : Room r g w) : scale r g w ≤ 6/5 * size (Digit r g) := by
  have hw : (5:ℝ) ≤ w := by exact_mod_cast h.many
  exact mul_le_mul_of_nonneg_right (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5) hw]) h.digit_pos.le

theorem Room.budget (h : Room r g w) :
    size (Digit r g) + Real.exp w * ((partials r g).card+(w:ℝ)) ≤ scale r g w := by
  have hw := Nat.cast_pos (α:=ℝ) |>.mpr h.wp
  rw [scale,add_mul,one_mul,one_div,inv_mul_eq_div]
  apply add_le_add_right
  apply (le_div_iff₀ hw).mpr
  linarith only [h.fits]

theorem Room.power (h : Room r g w) :
    scale r g w ^ w ≤ Real.exp 1 * size (Digit r g) ^ w := by
  have hw := Nat.cast_pos (α:=ℝ) |>.mpr h.wp
  rw [scale,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h.digit_pos.le _)
  refine (pow_le_pow_left₀ (by positivity)
    (show 1+1/(w:ℝ) ≤ Real.exp (1/w) by linarith only [Real.add_one_le_exp (1/(w:ℝ))]) _).trans ?_
  rw [← Real.exp_nat_mul,mul_one_div,div_self hw.ne']

theorem fibre_le {S T : Type} (f : S → T) (D : Finset S) (b : T) :
    (fibre f D b).card ≤ D.card := card_filter_le _ _

theorem Room.collision (h : Room r g w) (hd : D.card ≤ w) (b : Tag r d) :
    letterSum w D w b ≤ scale r g w := by
  have hs : ((rows D b).card:ℝ) ≤ w := by
    rw [row_size]
    exact_mod_cast (fibre_le Prod.fst D b).trans hd
  rw [sum_formula]
  apply le_trans _ h.budget
  linarith only [mul_le_mul_of_nonneg_right hs (Real.exp_pos w).le,
    Nat.cast_nonneg (α:=ℝ) (rows D b).card]

theorem Room.hit (h : Room r g w) (D : Finset (Core r d g)) (b : Tag r d) :
    letterSum w D (-1) b ≤ scale r g w - 3/5 * (rows D b).card := by
  have ht : Real.exp (-1) ≤ 2/5 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_gt_d9]
  rw [sum_formula]
  linarith only [h.budget,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (rows D b).card),
    mul_nonneg (Real.exp_pos w).le (Nat.cast_nonneg (α:=ℝ) w)]

theorem Room.mean (h : Room r g w) (ht : 0 < size (Tag r d)) (D : Finset (Core r d g)) :
    ∑ b, letterSum w D (-1) b / scale r g w ≤
      (1-Side.portion D/2)*size (Tag r d) := by
  rw [← sum_div,div_le_iff₀ h.scale_pos]
  refine (sum_le_sum fun b _ => h.hit D b).trans ?_
  rw [sum_sub_distrib,← mul_sum,rows_card,sum_const,nsmul_eq_mul,card_univ]
  have hn := h.digit_pos
  rw [Side.portion,size_prod]
  change size (Tag r d)*scale r g w - _ ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.scale_le (Nat.cast_nonneg (α:=ℝ) D.card)]

end
end Robust.Design
