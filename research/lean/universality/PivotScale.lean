import PivotCritical

/-!
# The sprinkling cost is negligible at the clique isolation scale
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem log_small (ha : 0 < α) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x * Real.log n ≤ (n:ℝ)^α := by
  have hh : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^α) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hx := hh.const_mul x
  rw [mul_zero] at hx
  filter_upwards [hx.eventually_le_const (by norm_num : (0:ℝ) < 1),
    eventually_gt_atTop (0:ℕ)] with n h hn
  rwa [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at h

theorem root_upper (hΔ : 2 ≤ Δ) (ha : 0 < α) (hx : 0 ≤ x) :
    ∀ᶠ n : ℕ in atTop, x * critical n Δ ≤ (n:ℝ)^(-exponent (Δ+1)+α) := by
  let b := (Δ+1).choose 2
  have hb : 0 < b := Nat.choose_pos (by omega)
  have ha' : 0 < α * b := by positivity
  filter_upwards [eventually_ge_atTop (2*Δ+1),log_small ha' (x^b*fudge Δ)] with n hn hh
  have h : 0 < n := by omega
  have h₀ : 0 < (n-1).choose Δ := Nat.choose_pos (by omega)
  refine (pow_le_pow_iff_left₀ (mul_nonneg hx (crit_nn h _)) (by positivity) hb.ne').mp ?_
  rw [mul_pow,crit_pow h hΔ,Real.rpow_add (by positivity),mul_pow]
  change x^b * meanUnit n Δ ≤ rate n (exponent (Δ+1))^b * ((n:ℝ)^α)^b
  rw [rate_pow h,←Real.rpow_mul_natCast (by positivity),meanUnit,
    inv_mul_eq_div,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h)
  refine (mul_le_mul_of_nonneg_left (binomial_lower hn) (show 0 ≤ x^b * Real.log n by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) ((n-1).choose Δ))]

theorem spare_rate (hΔ : 2 ≤ Δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1+ε/2) * critical n Δ +
      rate n (exponent (Δ+1) + margin (Δ+1)) ≤ (1+ε)*critical n Δ := by
  have ht := rate_vanish (margin_pos (show 3 ≤ Δ+1 by omega))
  filter_upwards [ht.eventually_le_const (by positivity : 0 < ε/2),eventually_ge_atTop (Δ+1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hh hn hl
  rw [rate_add (by omega)]
  linarith [mul_le_mul (root_lower hΔ hn hl) hh (rate_pos (by omega) _).le (crit_nn (by omega) Δ)]

end
end Flagship.Containers.Routing.Universality.Pivot
