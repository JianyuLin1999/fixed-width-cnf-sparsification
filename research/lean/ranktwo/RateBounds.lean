import RateMeans

/-!
# Algebraic estimates for the midpoint and logarithmic ratio
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

theorem half_upper (ht : 0 ≤ t) : 2*halfGap t ≤ middle t^2 := by
  apply sub_nonneg.mp
  apply up (F:=fun s => middle s^2 - 2*halfGap s)
    (g:=fun s => 2*(middle s-sat s)*pace s) ht (by simp [middle,halfGap,rebate0])
  · intro s hs
    convert ((d_middle hs).pow 2).sub ((d_half hs).const_mul 2) using 1 <;> try rfl
    ring
  intro s hs
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (sat_upper hs))) (pace_pos hs).le

theorem half_lower (ht : 0 ≤ t) : middle t^2-middle t^4/6 ≤ 2*halfGap t := by
  apply sub_nonneg.mp
  apply up (F:=fun s => 2*halfGap s-(middle s^2-middle s^4/6))
    (g:=fun s => 2*(sat s-(middle s-middle s^3/3))*pace s)
    ht (by simp [middle,halfGap,rebate0])
  · intro s hs
    have h := d_middle hs
    convert ((d_half hs).const_mul 2).sub ((h.pow 2).sub ((h.pow 4).div_const 6)) using 1 <;>
      try rfl
    ring
  intro s hs
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (sat_lower hs))) (pace_pos hs).le

theorem ratio_log (ht : 0 ≤ t) :
    2*(t/(2+t)) + 2/3*(t/(2+t))^3 ≤ log (1+t) := by
  apply sub_nonneg.mp
  apply up (F:=fun s => log (1+s) - (2*(s/(2+s)) + 2/3*(s/(2+s))^3))
    (g:=fun s => s^4/((1+s)*(2+s)^4)) ht (by norm_num)
  · intro s hs
    have h := hasDerivAt_id' s
    have h₁ : 0 < 2+s := by positivity
    have h₂ : 0 < 1+s := by positivity
    have hh : HasDerivAt (fun x => x/(2+x)) (2/(2+s)^2) s := by
      convert h.div (h.const_add 2) h₁.ne' using 1 <;> try rfl
      ring
    convert ((h.const_add 1).log h₂.ne').sub
      ((hh.const_mul 2).add ((hh.pow 3).const_mul (2/3))) using 1 <;> try rfl
    change _ = 1/(1+s)-(2*(2/(2+s)^2)+(2/3)*(3*(s/(2+s))^2*(2/(2+s)^2)))
    rw [div_pow s]
    field_simp
    ring
  intro s hs
  positivity

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
