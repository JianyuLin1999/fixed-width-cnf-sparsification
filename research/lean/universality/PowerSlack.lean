import SpanningEstimate

/-!
# A fixed arbitrarily small power absorbs the logarithmic costs
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

theorem factor_grows (ha : 0 < α) : Tendsto (factor α) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

theorem scale_eventually (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, 32*scale n ≤ factor α n ^ 2 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),(factor_grows ha).eventually_ge_atTop 1,
    (factor_grows ha).eventually_ge_atTop (192 + 128/α)] with n hn h₁ h₂
  have h₃ : Real.log n ≤ factor α n / α := by
    have h := Real.log_le_sub_one_of_pos (by unfold factor; positivity : 0 < factor α n)
    rw [factor,Real.log_rpow (by positivity)] at h
    rw [le_div_iff₀ ha,factor]
    linarith
  calc
    _ ≤ 32 * (6+4*Real.log n) := by gcongr;exact scale_le hn
    _ ≤ 32 * (6+4*(factor α n / α)) := by gcongr
    _ ≤ (192 + 128/α) * factor α n := by
      rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
      linarith
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right h₂ (by linarith)

theorem split_eventually (he : 0 < ε) (ρ : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2*strength ρ (ε/16) n ≤ (n:ℝ)^(-1/ρ+ε) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (factor_grows (show 0 < ε/2 by positivity)).eventually_ge_atTop 2] with n hn hh
  have ht : -1/ρ+ε = ε/2+(-1/ρ+8*(ε/16)) := by ring
  rw [ht,Real.rpow_add (by positivity)]
  exact mul_le_mul_of_nonneg_right hh (by unfold strength; positivity)

theorem vanish : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

end
end Flagship.Containers.Routing.Universality
