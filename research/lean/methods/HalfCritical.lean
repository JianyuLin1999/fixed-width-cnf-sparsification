import HalfUniform

/-!
# A matching bound at the sparse end of the critical curve
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

theorem penalty_bound (hr : 1 < r)
    (he : √(m:ℝ)*t = width r - 4) :
    penalty m r t ≤ 1/width r := by
  have hb := width_pos hr
  have hn : (m:ℝ)*t^2 = (width r-4)^2 := by
    rw [←he,mul_pow,sq_sqrt (by positivity)]
  have hl : 2*width r ≤ log r - (m*rate t+2*t*√m) := by
    linarith [width_sq hr,mul_le_mul_of_nonneg_left (rate_bound t)
      (Nat.cast_nonneg (α:=ℝ) m)]
  have hu : exp (2*width r) ≤ r*exp (-(m*rate t+2*t*√m)) := by
    refine (exp_le_exp.mpr hl).trans_eq ?_
    rw [sub_eq_add_neg,exp_add,exp_log (by exact_mod_cast (by omega : 0 < r))]
  have hx : width r ≤ r*((1/2:ℝ)*exp (-(m*rate t+2*t*√m))) := by
    linarith [add_one_le_exp (2*width r)]
  rw [penalty,exp_neg,←one_div]
  exact one_div_le_one_div_of_le hb (hx.trans (by linarith [add_one_le_exp ((r:ℝ)*(1/2*exp (-(m*rate t+2*t*√m))))]))

theorem normal_obstruction (hm : 0 < m) (hr : 1 < r) (hb : 4 < width r) :
    √(m:ℝ)*width r*(1 - (width r)^2 / (2*m) - 8/width r) ≤
      (m:ℝ) - 2*capacity m r := by
  have hb' := width_pos hr
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr (by positivity)
  let t := (width r-4)/√(m:ℝ)
  have ht : 0 < t := div_pos (by linarith) hs
  have he : √(m:ℝ)*t = width r - 4 := by unfold t;field_simp
  have hx : (m:ℝ) * t = √m*(width r-4) := by
    rw [←he,←mul_assoc,←sq,sq_sqrt (by positivity)]
  have hu : t^2 ≤ width r ^2 / (m:ℝ) := by
    rw [show t^2 = (width r-4)^2/(m:ℝ) by unfold t; rw [div_pow,sq_sqrt (by positivity)]]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hv : (m:ℝ)*t^2*t ≤ √m*width r * (width r^2/(m:ℝ)) := by
    rw [mul_right_comm]
    exact mul_le_mul (by rw [hx];nlinarith) hu (sq_nonneg _) (by positivity)
  have hl : √m*(width r-4) - √m*width r * (width r^2/(2*m)) ≤ m * tanh t := by
    rw [show width r ^ 2 / (2*(m:ℝ)) = width r ^ 2 / (m:ℝ)/2 by ring]
    linarith [mul_le_mul_of_nonneg_left (tanh_lower ht.le) (Nat.cast_nonneg (α:=ℝ) m)]
  have h₁ : (m:ℝ)*tanh t*penalty m r t ≤ √m := by
    have h₂ : (m:ℝ)*tanh t ≤ √m * width r := by
      linarith [mul_le_mul_of_nonneg_left (tanh_upper ht.le) (Nat.cast_nonneg (α:=ℝ) m)]
    refine (mul_le_mul h₂ (penalty_bound hr he) (exp_pos _).le (by positivity)).trans_eq ?_
    field_simp
  have hp := price_upper hm (by omega : 0 < r) ht
  unfold relaxed slack at hp
  have hj : √(m:ℝ)*width r*(8/width r) = 8*√m := by field_simp
  linarith

theorem critical (hm : 0 < m) (hr : 1 < r) (hb : 4 < width r) :
    1 - (width r)^2 / (2*m) - 8/width r ≤ correction m r ∧
    correction m r ≤ 1 + 1/(width r)^2 := by
  have hp := width_pos hr
  refine ⟨(le_div_iff₀ (by positivity : 0 < √(m:ℝ)*width r)).mpr ?_,correction_upper hm hr⟩
  rw [mul_comm]
  exact normal_obstruction hm hr hb

end
end Flagship.Containers.Routing.Half
