import BendUniform

/-!
# Two tangent lines bound the loss of the final rectangular component
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def width (t : ℝ) := t * chance t ^ 2 / (1+chance t)

theorem width_nn (ht : 0 ≤ t) : 0 ≤ width t := by
  have := chance_nn ht
  unfold width
  positivity

theorem width_le (ht : 0 ≤ t) : width t ≤ min (t/2) (t^3) := by
  have hx := chance_nn ht
  have hh := (chance_top t).le
  have hu : chance t ≤ t := by unfold chance; linarith [add_one_le_exp (-t)]
  have hd : 0 < 1+chance t := by positivity
  apply le_min
  · rw [width,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left
      (show 2*chance t ^ 2 ≤ 1+chance t by nlinarith) ht]
  exact (div_le_self (by positivity) (by linarith : 1 ≤ 1+chance t)).trans
    (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu 2) ht])

theorem mix (hx : 0 ≤ x) (hu : x ≤ 1) (a b : ℝ) :
    exp ((1-x)*a + x*b) ≤ (1-x)*exp a + x*exp b := by
  exact convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b)
    (sub_nonneg.mpr hu) hx (by ring)

theorem first_line (ht : 0 ≤ t) (x : ℝ) :
    exp (chance t * (-(t*x))) ≤ 1 - chance (t*x)*chance t := by
  have hh := mix (chance_nn ht) (chance_top t).le 0 (-(t*x))
  rw [mul_zero,zero_add,exp_zero] at hh
  unfold chance at *
  linarith only [hh]

theorem last_line (ht : 0 ≤ t) (x : ℝ) :
    exp (-(t-rebate t) + (chance t/(1+chance t))*(t*(1-x))) ≤ 1 - chance (t*x)*chance t := by
  have hp := chance_nn ht
  have hd : 0 < 1+chance t := by positivity
  have hn : 0 ≤ chance t/(1+chance t) := by positivity
  have hu : chance t/(1+chance t) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hh := mix hn hu 0 (t*(1-x))
  rw [mul_zero,zero_add,exp_zero] at hh
  rw [exp_add,neg_sub,sub_eq_add_neg,exp_add,rebate_exp ht]
  refine (mul_le_mul_of_nonneg_left hh (mul_pos (show 0 < 2-exp (-t) by
    linarith [safe_time ht]) (exp_pos (-t))).le).trans_eq ?_
  have he : exp (-t) * exp (t*(1-x)) = exp (-(t*x)) := by
    rw [←exp_add]; congr 1; ring
  rw [show 2-exp (-t) = 1+chance t by unfold chance; ring]
  rw [show 1-chance (t*x)*chance t = exp (-t)+exp (-(t*x))*chance t by unfold chance; ring]
  rw [←he]
  field_simp
  ring

theorem rectangle (ht : 0 ≤ t) (hx : 0 ≤ x) (hu : x ≤ 1) :
    exp (-((t-rebate t)*x + width t * (x*(1-x)))) ≤ 1 - chance (t*x)*chance t := by
  let a := chance t * (-(t*x))
  let b := -(t-rebate t) + (chance t/(1+chance t))*(t*(1-x))
  have he : -((t-rebate t)*x + width t * (x*(1-x))) = (1-x)*a + x*b := by
    have := chance_nn ht
    unfold a b width
    field_simp
    ring
  rw [he]
  refine (mix hx hu a b).trans ?_
  have hl : exp a ≤ 1-chance (t*x)*chance t := first_line ht x
  have hr : exp b ≤ 1-chance (t*x)*chance t := last_line ht x
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left hr hx]

theorem boxes (ht : 0 ≤ t) (hx : 0 ≤ x) (hu : x ≤ 1) (m : ℕ) :
    exp (-((t-rebate t)*(m+x) + width t*(x*(1-x)))) ≤ Pair.testCurve m x t := by
  rw [show -((t-rebate t)*(m+x) + width t*(x*(1-x))) =
    m * (-(t-rebate t)) + -((t-rebate t)*x + width t*(x*(1-x))) by ring,
    exp_add,exp_nat_mul,Pair.testCurve]
  exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le (pair_curve ht).le m)
    (rectangle ht hx hu) (exp_pos _).le (pow_nonneg ((exp_pos _).le.trans (pair_curve ht).le) m)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
