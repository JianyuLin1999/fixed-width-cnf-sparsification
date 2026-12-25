import SpectrumUniformSecond
import SpectrumLimit

/-!
# Moving price limits at both endpoints of the unit interval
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

def residual (i : ℕ) (T t : ℝ) (strict : Bool) :=
  (worst (i+1) T t strict - exp (-(t*T))) / ((1-exp (-(t*T)))*exp (-t))

theorem moving_second {f : ℝ → ℝ} (i : ℕ) (strict : Bool)
    (hf : ∀ᶠ t in atTop, 0 < f t ∧ f t ≤ 1) :
    Tendsto (fun t => residual i (f t) t strict) atTop (𝓝 (i:ℝ)) := by
  let h := max 12 (i+1)
  have hr : i+1 ≤ 2^h := (le_max_right _ _).trans Nat.lt_two_pow_self.le
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (decay (unitRate_pos (i+1)) (unitConstant i h)) (.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [hf,eventually_ge_atTop (startTime (i+1) h)] with t ht hl
  simpa only [Real.norm_eq_abs,residual] using uniform_second (le_max_left _ _) hr hl ht.1 ht.2 strict

theorem residual_eq (i : ℕ) (strict : Bool) (ht : 0 < t) (hT : 0 < T) :
    worst (i+1) T t strict - exp (-(t*T)) =
      (1-exp (-(t*T)))*exp (-t)*residual i T t strict := by
  have hp : 0 < 1-exp (-(t*T)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht hT)))
  exact (mul_div_cancel₀ _ (mul_pos hp (exp_pos _)).ne').symm

theorem near_zero {f : ℝ → ℝ} (i : ℕ) (strict : Bool)
    (hf : ∀ᶠ t in atTop, 0 < f t ∧ f t ≤ 1)
    (hx : Tendsto (fun t => t*f t) atTop (𝓝 x)) :
    Tendsto (fun t => exp t * (worst (i+1) (f t) t strict - exp (-(t*f t))))
      atTop (𝓝 ((1-exp (-x))*i)) := by
  have he : Tendsto (fun t => exp (-(t*f t))) atTop (𝓝 (exp (-x))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hx.neg
  refine ((tendsto_const_nhds.sub he).mul (moving_second i strict hf)).congr' ?_
  filter_upwards [hf,eventually_gt_atTop (0:ℝ)] with t ht ht'
  rw [residual_eq i strict ht' ht.1,mul_comm (1-exp (-(t*f t))) (exp (-t)),←mul_assoc,←mul_assoc,←exp_add,
    add_neg_cancel,exp_zero,one_mul]

theorem near_one {f : ℝ → ℝ} (i : ℕ) (strict : Bool)
    (hf : ∀ᶠ t in atTop, 0 < f t ∧ f t ≤ 1)
    (hx : Tendsto (fun t => t*(1-f t)) atTop (𝓝 x)) :
    Tendsto (fun t => exp (t*f t) * worst (i+1) (f t) t strict)
      atTop (𝓝 (1+exp (-x)*i)) := by
  have he : Tendsto (fun t => exp (-(t*(1-f t)))) atTop (𝓝 (exp (-x))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hx.neg
  have he' := he.sub Real.tendsto_exp_neg_atTop_nhds_zero
  rw [sub_zero] at he'
  refine (tendsto_const_nhds.add (he'.mul (moving_second i strict hf))).congr' ?_
  filter_upwards [hf,eventually_gt_atTop (0:ℝ)] with t ht ht'
  have h₁ := congrArg (exp (t*f t) * ·) (residual_eq i strict ht' ht.1)
  have h₂ : exp (t*f t)*exp (-(t*f t)) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have h₃ : exp (t*f t)*exp (-t) = exp (-(t*(1-f t))) := by
    rw [←exp_add]; congr 1; ring
  rw [mul_sub,h₂,←mul_assoc,←mul_assoc,mul_sub,mul_one,h₂,sub_mul,h₃,one_mul] at h₁
  exact (eq_comm.mp (sub_eq_iff_eq_add'.mp h₁))

end
end Flagship.Containers.Routing.Precision.Spectrum
