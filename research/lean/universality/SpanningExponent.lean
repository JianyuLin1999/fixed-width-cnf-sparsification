import SpanningMoment

/-!
# The matching lower exponent for bounded-degree universality
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

theorem choose_formula (d : ℕ) :
    2 * ((d+1).choose 2:ℝ) = ((d:ℝ)+1)*d := by
  have hh := Nat.descFactorial_eq_factorial_mul_choose (d+1) 2
  norm_num [Nat.descFactorial,Nat.factorial] at hh
  exact_mod_cast (by nlinarith : 2*(d+1).choose 2 = (d+1)*d)

theorem lower_estimate (hn : 2*(Δ+1) ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : p ≤ (n:ℝ)^(-2/((Δ:ℝ)+1)-ε)) :
    degreeSuccess n Δ p ≤ (2*((Δ:ℝ)+1)) * (n:ℝ)^(-(ε*((Δ+1).choose 2))) := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : (n:ℝ)^(Δ+1) * ((n:ℝ)^(-2/((Δ:ℝ)+1)-ε))^((Δ+1).choose 2) =
      n * (n:ℝ)^(-(ε*((Δ+1).choose 2))) := by
    rw [←Real.rpow_mul_natCast h₀.le,←Real.rpow_natCast,←Real.rpow_add h₀]
    conv_rhs => lhs; rw [←Real.rpow_one (n:ℝ)]
    rw [←Real.rpow_add h₀]
    congr 1
    push_cast
    field_simp
    linarith [choose_formula Δ]
  apply le_of_mul_le_mul_left _ h₀
  refine (clique_bound hn hp hp').trans ?_
  calc
    _ ≤ (2*((Δ:ℝ)+1)) * ((n:ℝ)^(Δ+1)*((n:ℝ)^(-2/((Δ:ℝ)+1)-ε))^((Δ+1).choose 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu _)
        (by positivity)) (by positivity)
    _ = _ := by rw [he]; ring

theorem degree_lower (hΔ : 2 ≤ Δ) (he : 0 < ε) (p : ℕ → ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p n ∧ p n ≤ 1 ∧ p n ≤ (n:ℝ)^(-2/((Δ:ℝ)+1)-ε)) :
    Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 0) := by
  have h₁ : 0 < (Δ+1).choose 2 := Nat.choose_pos (by omega)
  have h₂ : 0 < ε*((Δ+1).choose 2) := by positivity
  have h₃ := ((tendsto_rpow_neg_atTop h₂).comp
    tendsto_natCast_atTop_atTop).const_mul (2*((Δ:ℝ)+1))
  rw [mul_zero] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃ ?_ ?_
  · filter_upwards [hp] with n hn
    change 0 ≤ degreeSuccess n Δ (p n)
    conv_lhs => rw [←coin_fixed (pairs n) (p n) 0]
    exact coin_mono hn.1 hn.2.1 fun _ _ => mark_nonneg _
  filter_upwards [hp,eventually_ge_atTop (2*(Δ+1))] with n hh hn
  exact lower_estimate hn hh.1 hh.2.1 hh.2.2

end
end Flagship.Containers.Routing.Universality
