import RateUpperSite

/-!
# A rescaled pair forces quadratic growth of the upper coefficient
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {t C : ℝ}

theorem ValidUpper.pair (h : ValidUpper t C) (ht : 0 < t) :
    t^2 * (1 - rebate 1) - (t - rebate t) ≤ 2*C := by
  let A : Finset Bool := {false}
  let B : Finset Bool := {true}
  let w : Bool → ℝ := fun _ => 1/t
  have hw : ∀ i, 0 < w i := fun _ => one_div_pos.mpr ht
  have hd : Disjoint A B := by simp [A,B]
  have hr := rectangle_rank hd
  have hf := rectangle_free hd
  have price_pair : Fragments.price w (rectangle A B) = 1/t^2 := by
    rw [show rectangle A B = ({{false,true}} : Graph Bool) from point_rectangle _ _,
      Fragments.price,sum_singleton,prod_pair (by decide : false ≠ true)]
    simp only [w,←pow_two,div_pow,one_pow]
  have loss_pair : Dloss (rectangle A B) (A ∪ B) w t = 1 - rebate 1 := by
    have hv : vol w A = 1/t := by simp [vol,w,A]
    have hu : vol w B = 1/t := by simp [vol,w,B]
    rw [Dloss,rectangle_law hd,hv,hu,mul_one_div,div_self ht.ne',
      kernel,←pow_two,←pair_curve zero_le_one,log_exp,neg_neg]
  have he : rho (rectangle A B) w (A ∪ B) ≤ 2 * (1/t^2) := by
    have hh : Free (rectangle A B) (A ∪ B) := fun i _ => hf i
    apply ((Layout.clear _ hh).bound hw).trans
    rw [links,cross_total hr hf,price_pair]
  have hc := (rebate_pos ht).le.trans (h.singleton ht)
  have hl := (h.all_edges ht hr hw).trans (mul_le_mul_of_nonneg_left he hc)
  rw [loss_pair,price_pair] at hl
  field_simp at hl
  linarith only [hl]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
