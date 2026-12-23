import WalkRows

/-!
# Sufficient prices without a condition on the number of base vertices
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
variable [Fintype V]

theorem via_tilt (hr : ranked H W r) (hm : 0 < m) (hq : 1 ≤ q) (hy : 0 < y)
    (ht : 0 < t) (hd : q ≤ y*(m/2-d))
    (h : (r:ℝ) * trial m (fun i => exp (2*t*((m:ℝ)/2-d-i))) ≤ 1/2) :
    τ q H ≤ mean m H y := by
  refine sample hr hm (show 0 < 2*t/y by positivity) hq hy.le
    (le_trans (mul_le_mul_of_nonneg_left (trial_mono ?_ _) (by positivity)) h)
  intro i
  apply exp_le_exp.mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ hy]
  linarith only [mul_le_mul_of_nonneg_left hd ht.le]

theorem entropy (hr : ranked H W r) (hm : 0 < m) (hq : 1 ≤ q) (hy : 0 < y)
    (ht : 0 < t) (hd : q ≤ y*slack m t) (h : (r:ℝ)*exp (-m*rate t) ≤ 1/2) :
    τ q H ≤ mean m H y := by
  refine via_tilt hr hm hq hy ht (d := (m:ℝ)*tanh t/2) ?_ ?_
  · unfold slack at hd
    linarith
  rw [centered]
  unfold rate at h
  rw [show -(m:ℝ)*(t*tanh t-log (cosh t)) =
    -(2*t*(m*tanh t/2)) + m * log (cosh t) by ring,exp_add,exp_nat_mul,exp_log (cosh_pos _)] at h
  exact h

theorem quadratic (hr : ranked H W r) (hm : 0 < m) (hq : 1 ≤ q) (hy : 0 < y)
    (hd : 0 < d) (hs : q ≤ y*(m/2-d)) (h : (r:ℝ)*exp (-(2*d^2/m)) ≤ 1/2) :
    τ q H ≤ mean m H y := by
  refine via_tilt hr hm hq hy (show 0 < 2*d/m by positivity) hs ?_
  refine (mul_le_mul_of_nonneg_left (mgf _ _ _) (by positivity)).trans ?_
  rw [show -(2*(2*d/m)*d)+(m:ℝ)*(2*d/m)^2/2 = -(2*d^2/m) by field_simp; ring]
  exact h

def normal (m r : ℕ) := ((m:ℝ) - √m * width r * (1 + 1/(width r)^2))/2

theorem restoring (hr : ranked H W r) (hm : 0 < m) (hk : 1 < r)
    (hq : 1 ≤ q) (hy : 0 < y) (hs : q ≤ y * normal m r) :
    τ q H ≤ mean m H y := by
  have hw := width_pos hk
  have h₀ : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let d := √(m:ℝ) * width r * (1 + 1/(width r)^2)/2
  have hd : 0 < d := by unfold d; positivity
  have he : 2*d^2/m = log r + 1 + 1/(2*(width r)^2) := by
    unfold d
    rw [div_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
    conv_rhs => rw [show log r = width r ^ 2/2 by linarith [width_sq hk]]
    field_simp
    ring
  refine quadratic hr hm hq hy hd ?_ ?_
  · unfold d
    unfold normal at hs
    linarith
  have hh : 0 < 1/(2*(width r)^2) := by positivity
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -(2*d^2/m) ≤ -(log r + 1) by linarith)) h₀.le).trans ?_
  rw [exp_neg,exp_add,exp_log h₀,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) h₀.le]

end
end Flagship.Containers.Routing.Half.Walk
