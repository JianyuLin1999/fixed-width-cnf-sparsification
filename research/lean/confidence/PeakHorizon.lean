import PeakAllowance

/-!
# Passing from the polynomial horizon to all larger times
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem post_horizon (hh : 12 ≤ h) (ht : horizonCut h ≤ t) :
    Late (2^h) t ((2:ℝ)^(h+6))⁻¹ := by
  have hv : (12:ℝ) ≤ h := by exact_mod_cast hh
  have hz : (2:ℝ)^(h+6) ≤ Real.exp (h+6) := by simpa using two_power (h+6)
  apply late_of (by positivity)
  · rw [one_div]
    apply (inv_le_inv₀ (by positivity) (by norm_num)).mpr
    rw [pow_add]
    have ha : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
    linarith
  · push_cast
    rw [←div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [inv_pow,←div_eq_mul_inv,one_le_div (by positivity)]
  apply le_trans (pow_le_pow_left₀ (by positivity) hz _) (le_trans ?_ ht)
  rw [←Real.exp_nat_mul,horizonCut]
  exact Real.exp_le_exp.mpr (by push_cast; linarith)

end
end Flagship.Containers.Routing.Precision
