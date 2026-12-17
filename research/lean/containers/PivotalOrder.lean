import PivotalMethods

/-!
# Asymptotic order of the one-round mean criterion
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem weak_upper (he : 0 < e) (hl : ((2+e)^2/e^2) ≤ Real.log r) :
    MeanBound r (Real.log r/((1+e)*r)) 1 := by
  have hl₀ := lt_of_lt_of_le (by positivity) hl
  have hr₀ : 1 < (r:ℝ) := (Real.log_pos_iff (by positivity)).mp hl₀
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  let x := 2 * Real.log r / (2+e)
  have hx : 0 < x := by unfold x; positivity
  have ht : (2+e)/e ≤ Real.log r-x := by
    unfold x
    field_simp
    field_simp at hl
    nlinarith
  have ha : (2+e)/e ≤ Real.exp (Real.log r - x) := by
    linarith [Real.add_one_le_exp (Real.log r-x)]
  rw [Real.exp_sub,Real.exp_log (by linarith)] at ha
  have hb := (div_le_div_iff₀ he (Real.exp_pos x)).mp ha
  refine method hr' (by positivity) one_pos hx ?_
  unfold x at *
  field_simp
  linarith

theorem quadratic (hc : 0 ≤ c) (r : ℕ) :
    1 + (r:ℝ)*c + r*((r:ℝ)-1)/2*c^2 ≤ (1+c)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hh : 0 ≤ (r:ℝ)*((r:ℝ)-1) := by
      cases r with
      | zero => norm_num
      | succ n => push_cast; ring_nf; positivity
    rw [pow_succ (1+c)]
    push_cast
    linarith [mul_nonneg hh (pow_nonneg hc 3),
      mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+c by positivity)]

theorem strong_floor (hr : 0 < r) (hc : 0 < c) (h : MeanBound r c (1/(4*c))) :
    ((r:ℝ)-1)/6 ≤ 1/c := by
  have ht := necessary hr hc (by positivity) h
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at ht
  have hh := quadratic hc.le r
  rw [le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*c by positivity)
  linarith

theorem strong_upper (hr : 0 < r) (hc : 0 < c) (h : 2*(r:ℝ)*c ≤ 1) :
    MeanBound r c (1/(4*c)) := by
  refine method hr hc (by positivity) (show (0:ℝ) < 1 by norm_num) ?_
  rw [add_mul,mul_right_comm (1/(4*c)),show 1/(4*c)*c = 1/4 by field_simp]
  linarith [Real.exp_one_lt_three]

end Pivotal

end
end Flagship.Containers.Routing
