import SpectrumPanelBound

/-!
# Choosing a tolerance that balances both errors
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Filter Topology

def tune (t : ℝ) := 2*log t / t

def factor (h k : ℕ) (a : ℝ) := 17*(k:ℝ)^2 + prefactor h k a

theorem tune_limit : Tendsto tune atTop (𝓝 0) := by
  unfold tune
  simpa [←mul_div_assoc] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul 2

theorem precision_limit (C : ℝ) :
    Tendsto (fun t : ℝ => C*(log t)^2 / t) atTop (𝓝 0) := by
  simpa [←mul_div_assoc] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul C

theorem tune_bill (k : ℕ) :
    ∀ᶠ t in atTop, (k:ℝ)*(4*(tune t)^2)+tune t ≤ 1 := by
  have ht := (((tune_limit.pow 2).const_mul 4).const_mul (k:ℝ)).add tune_limit
  filter_upwards [ht.eventually (gt_mem_nhds (show
    (k:ℝ)*(4*(0:ℝ)^2)+0 < 1 by norm_num))] with _ h
  exact h.le

theorem tune_price (h k : ℕ) (a : ℝ) (ht : 0 < t) (hx : 1 ≤ log t)
    (hd : tune t ≤ 1/16) :
    expense h k a t (tune t) + (k:ℝ)^2 * exp (-(t/4)) ≤ factor h k a * (log t)^2 / t := by
  have h₁ : exp (-(t*(tune t/2))) = 1/t := by
    rw [show t*(tune t/2) = log t by unfold tune; field_simp,exp_neg,exp_log ht,one_div]
  have h₂ : exp (-(t/4)) ≤ 1/t := by
    rw [←h₁]
    exact exp_le_exp.mpr (by nlinarith)
  have h₃ : 1 ≤ (log t)^2 := by nlinarith
  have h₄ : 0 ≤ (k:ℝ)^2 + prefactor h k a := by unfold prefactor; positivity
  unfold expense
  rw [h₁]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans ?_
  unfold factor tune
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₃ h₄]

end
end Flagship.Containers.Routing.Precision.Spectrum
