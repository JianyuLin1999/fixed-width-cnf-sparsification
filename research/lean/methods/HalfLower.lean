import HalfCompression
import HalfDeviation
import PointAlert
import ResponseLaw

/-!
# Sufficient prices for the expected optimum of any sampled blow-up
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

def debt (m : ℕ) (d : ℝ) : ℝ := trial m fun i => max ((m:ℝ)/2-d-i) 0

theorem sharp_debt (ht : 0 < t) (m : ℕ) :
    debt m ((m:ℝ)*tanh t/2) ≤ exp (-m*rate t) / (2*t) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*t)).mpr
  rw [mul_comm,debt,trial,←law_scale]
  have h : trial m (fun i => exp (2*t*(m/2-(m:ℝ)*tanh t/2-i))) = exp (-m*rate t) := by
    rw [centered,rate,show -(m:ℝ)*(t*tanh t-log (cosh t)) =
      -(2*t*(m*tanh t/2)) + m * log (cosh t) by ring,
      exp_add,exp_nat_mul,exp_log (cosh_pos _)]
  rw [←h]
  apply law_mono (log_nonneg (by norm_num))
  intro S _
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*t),mul_zero]
  exact max_le (by linarith [Real.add_one_le_exp (2*t*(m/2-(m:ℝ)*tanh t/2-S.card))])
    (exp_pos _).le

variable [Fintype V]

def mean (m : ℕ) (H : Graph V) (y : ℝ) : ℝ :=
  law (univ : Finset (V × Fin m)) (Real.log 2) fun Z => τ y (induced (blow H m) Z)

theorem comparison (hr : ranked H W r) (hm : 0 < m) (hy : 0 ≤ y)
    {d : ℝ} (hd : d ≤ (m:ℝ)/2) :
    τ (y*(m/2-d)) H ≤ mean m H y + Fintype.card V * (y * debt m d) := by
  let U := (univ : Finset (V × Fin m))
  let f := fun Z : Finset (V × Fin m) => τ y (induced (blow H m) Z)
  let g := fun v : V => fun Z : Finset (V × Fin m) =>
    y * max ((m:ℝ)/2-d-(fibre Z v).card) 0
  have h (Z : Finset (V × Fin m)) : τ (y*(m/2-d)) H ≤ f Z + ∑ v, g v Z := by
    refine (deficit hr hm hy (mul_nonneg hy (sub_nonneg.mpr hd)) Z).trans_eq ?_
    congr 1
    refine sum_congr rfl fun v _ => ?_
    unfold g
    rw [mul_max_of_nonneg _ _ hy,mul_zero,←mul_sub]
  have h' := law_mono (W:=U) (f:=fun _ => τ (y*(m/2-d)) H)
    (g:=fun Z => f Z + ∑ v, g v Z) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (fun Z _ => h Z)
  rw [law_const,law_add',law_sum] at h'
  have he (v : V) : law U (log 2) (g v) = y * debt m d := by
    unfold g U
    rw [law_scale]
    exact congrArg (y * ·) (one_trial v (fun i => max ((m:ℝ)/2-d-i) 0) m)
  simp_rw [he] at h'
  rw [sum_const,card_univ,nsmul_eq_mul] at h'
  exact h'

theorem pay_step (hr : ranked H W r) (hm : 0 < m) (hy : 0 ≤ y) (hq : 0 < q)
    {d L : ℝ} (hb : ↑(Fintype.card V) * q ≤ L * τ q H) (hL : 0 ≤ L)
    (hd : debt m d ≤ a) (ha : 0 ≤ a)
    (h : q ≤ y*(m/2-d-L*a)) :
    τ q H ≤ mean m H y := by
  have hu : q ≤ y*(m/2-d) := by nlinarith [mul_nonneg hy (mul_nonneg hL ha)]
  have hv : d ≤ (m:ℝ)/2 := by nlinarith
  have hx := cost_scale hr.base hq.le ((one_le_div hq).mpr hu)
  rw [div_mul_cancel₀ _ hq.ne'] at hx
  have h' := hx.trans (comparison hr hm hy hv)
  rw [div_mul_eq_mul_div,div_le_iff₀ hq] at h'
  have he := mul_le_mul_of_nonneg_right h (cost_nn hr.base hq.le)
  have hf := mul_le_mul_of_nonneg_right hb (mul_nonneg hy ha)
  have hg := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ ↑(Fintype.card V)*y*q by positivity)
  apply le_of_mul_le_mul_right _ hq
  linarith

end
end Flagship.Containers.Routing.Half
