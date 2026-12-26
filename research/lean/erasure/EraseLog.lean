import ForceLaw

/-!
# Two-point logarithmic inequalities
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem exp_mix (hb : 0 ≤ b) (hb' : b ≤ 1) (x y : ℝ) :
    exp ((1-b)*x+b*y) ≤ (1-b)*exp x+b*exp y := by
  have hh := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hb') hb
    (exp_pos x).le (exp_pos y).le (sub_add_cancel 1 _)
  rwa [← exp_mul,← exp_mul,← exp_add,mul_comm x,mul_comm y] at hh

theorem log_mix (hb : 0 ≤ b) (hb' : b ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    (1-b)*log x+b*log y ≤ log ((1-b)*x+b*y) := by
  have hh := exp_mix hb hb' (log x) (log y)
  rw [exp_log hx,exp_log hy] at hh
  rwa [← exp_le_exp,exp_log (lt_of_lt_of_le (exp_pos _) hh)]

theorem mix_pos (hb : 0 ≤ b) (hb' : b ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1-b)*x+b*y := by
  have hh := exp_mix hb hb' (log x) (log y)
  rw [exp_log hx,exp_log hy] at hh
  exact (exp_pos _).trans_le hh

theorem log_dilate (hx : 0 < x) (hy : 0 < y) (z : ℝ)
    (hd : 0 < (1-exp (-z))*x + exp (-z)*y) :
    z * (exp (-z) * (log y-log x)) ≤
      z * (log ((1-exp (-z))*x + exp (-z)*y) - log x) := by
  rcases le_total 0 z with hz|hz
  · have hh := log_mix (exp_pos (-z)).le (exp_le_one_iff.mpr (neg_nonpos.mpr hz)) hx hy
    apply mul_le_mul_of_nonneg_left _ hz
    linarith
  have he : 0 < exp (-z) := exp_pos _
  have ha := log_mix (inv_pos.mpr he).le (inv_le_one_of_one_le₀
    (one_le_exp_iff.mpr (neg_nonneg.mpr hz))) hx hd
  rw [show (1-(exp (-z))⁻¹)*x+(exp (-z))⁻¹*((1-exp (-z))*x+exp (-z)*y) =
    y by field_simp; ring] at ha
  have hh := mul_le_mul_of_nonneg_left ha he.le
  rw [mul_add,←mul_assoc,←mul_assoc (exp (-z)),mul_sub,mul_inv_cancel₀ he.ne'] at hh
  exact mul_le_mul_of_nonpos_left (by linarith) hz

theorem exp_gain (hx : -1 ≤ x) (hx' : x ≤ 0) (z : ℝ) :
    exp (z*x) - 1 ≤ z * (exp (-z)*x) := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-(z*x))) (exp_pos (z*x)).le
  rw [←exp_add,add_neg_cancel,exp_zero] at hh
  have h : exp (z*x)-1 ≤ (z*x) * exp (z*x) := by linarith
  refine h.trans ?_
  rw [mul_comm (exp (-z)),← mul_assoc]
  rcases le_total 0 z with hz|hz
  · exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (show -z ≤ z*x by nlinarith))
      (mul_nonpos_of_nonneg_of_nonpos hz hx')
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show z*x ≤ -z by nlinarith))
    (mul_nonneg_of_nonpos_of_nonpos hz hx')

end
end Flagship.Containers.Routing.Erasure
