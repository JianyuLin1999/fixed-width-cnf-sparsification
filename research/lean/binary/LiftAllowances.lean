import LiftLimits

/-!
# Linear and polylogarithmically inflated auxiliary allowances
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ : ℝ} {γ : ℝ → ℝ}
variable {V V' : Piece n b} {full : Bool}
variable {P : Resource} {Q : Cost}

theorem polylog (hc : 0 ≤ C) (p : ℝ) :
    Subpower (fun ε => C*ε*(Real.log ε⁻¹)^p) := by
  constructor
  · filter_upwards [bit_scale.eventually_gt_atTop 0,
      Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hl h
    have he := h.1
    positivity
  intro σ hσ
  have hh := ((isLittleO_log_rpow_rpow_atTop p hσ).const_mul_left C).def zero_lt_one
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually hh,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hm h
  have he := h.1
  have hz : C*(Real.log ε⁻¹)^p ≤ (ε⁻¹)^σ := by
    have h₁ := Real.rpow_nonneg (by positivity : 0 ≤ ε⁻¹) σ
    simp only [Real.norm_eq_abs,one_mul,abs_of_nonneg h₁] at hm
    exact (le_abs_self _).trans hm
  rw [Real.rpow_sub he,Real.rpow_one]
  rw [Real.inv_rpow he.le] at hz
  simpa only [mul_left_comm,div_eq_mul_inv,← mul_assoc,mul_comm ε C]
    using mul_le_mul_of_nonneg_left hz he.le

theorem linear (hc : 0 ≤ C) : Subpower (fun ε => C*ε) := by
  simpa using polylog hc 0

theorem linear_constants (full : Bool) (hc : 0 ≤ C) :
    Leading (FeasibleAt full clauses (fun ε => C*ε)) (1/8) ∧
    Leading (FeasibleAt full literals (fun ε => C*ε)) (1/4) ∧
    Leading (FeasibleAt full signs (fun ε => C*ε)) 1 ∧
    Leading (FeasibleAt full varPeak (fun ε => C*ε)) 1 :=
  constants full (linear hc)

end
end Flagship.Binary.Lift
