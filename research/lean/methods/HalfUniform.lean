import HalfThreshold

/-!
# The upper bound on the price increase, without a logarithm of the row size
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

def width (r : ℕ) := √(2*log r)

def correction (m r : ℕ) := ((m:ℝ) - 2*capacity m r) / (√m * width r)

theorem width_sq (hr : 1 < r) : width r ^ 2 = 2 * log r :=
  sq_sqrt (mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hr.le)))

theorem width_pos (hr : 1 < r) : 0 < width r :=
  sqrt_pos.mpr (mul_pos (by norm_num) (log_pos (by exact_mod_cast hr)))

theorem normal_budget (hm : 0 < m) (hr : 1 < r) :
    ((m:ℝ) - √m * width r * (1 + 1/(width r)^2))/2 ≤ capacity m r := by
  let : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  have hp : 0 < r := by omega
  have hb := width_pos hr
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr (by positivity)
  let d := √(m:ℝ) * width r/2
  have hd : 0 < d := by unfold d;positivity
  have he : 2*d^2/m = log r := by
    unfold d
    rw [div_pow,mul_pow,sq_sqrt (by positivity),width_sq hr]
    field_simp
  have hz := shortfall hm hd
  rw [he,exp_neg,exp_log (by positivity)] at hz
  have h₁ : (m:ℝ)/2-d - r*(m/(4*d)*(r:ℝ)⁻¹) =
      ((m:ℝ) - √m * width r * (1 + 1/(width r)^2))/2 := by
    unfold d
    field_simp
    linarith [sq_sqrt (by positivity : 0 ≤ (m:ℝ))]
  rw [←h₁]
  apply budget_lower hm hp
  intro hx
  let F : Graph (Fin r) := {univ}
  have hF : ranked F univ r := by simp [ranked,F]
  have hv : τ 1 F = 1 := base_value (Fin r)
  have hn : (Fintype.card (Fin r):ℝ)*1 ≤ r*τ 1 F := by rw [hv,Fintype.card_fin]
  refine hv.symm.trans_le ?_
  exact pay_step hF hm (by positivity) (by norm_num) hn (by positivity) hz
    (by positivity) (by rw [div_mul_cancel₀ _ hx.ne'])

theorem correction_upper (hm : 0 < m) (hr : 1 < r) :
    correction m r ≤ 1 + 1/(width r)^2 := by
  have hp := width_pos hr
  apply (div_le_iff₀ (by positivity : 0 < √(m:ℝ) * width r)).mpr
  linarith [normal_budget hm hr]

theorem tanh_lower (ht : 0 ≤ t) : t * (1-t^2/2) ≤ tanh t := by
  rw [tanh_eq_sinh_div_cosh,div_eq_mul_inv]
  have h : 1-t^2/2 ≤ (cosh t)⁻¹ := by
    have hh := one_div_le_one_div_of_le (cosh_pos t) (cosh_le_exp_half_sq t)
    rw [one_div,one_div,←exp_neg] at hh
    linarith [add_one_le_exp (-(t^2/2))]
  exact (mul_le_mul_of_nonneg_left h ht).trans
    (mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr ht) (inv_nonneg.mpr (cosh_pos t).le))

theorem tanh_upper (ht : 0 ≤ t) : tanh t ≤ t := by
  have h := response ht
  simp only [tanh_zero] at h
  linarith

end
end Flagship.Containers.Routing.Half
