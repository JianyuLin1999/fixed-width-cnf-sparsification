import PivotTransfer

/-!
# Logarithmic losses and error allowances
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


theorem rate_le_one (hn : 0 < n) (ha : 0 ≤ α) : rate n α ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr ha)

theorem rate_vanish (ha : 0 < α) : Tendsto (fun n => rate n α) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

theorem poly_grows (ha : 0 < a) :
    Tendsto (fun n : ℕ => a*n) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop ha

theorem scale_vanish (ha : 0 < α) :
    Tendsto (fun n => Universality.scale n * rate n α) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rate_vanish (by positivity : 0 < α/2)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_nonneg (by positivity) (rate_pos hn _).le
  filter_upwards [eventually_gt_atTop (0:ℕ),scale_eventually (by positivity : 0 < α/4)]
    with n hn hh
  have h : (Universality.scale n:ℝ) ≤ factor (α/4) n ^ 2 := by
    linarith [Nat.cast_nonneg (α:=ℝ) (Universality.scale n)]
  refine (mul_le_mul_of_nonneg_right h (rate_pos hn α).le).trans_eq ?_
  rw [factor,rate,rate,←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
    ←Real.rpow_add (by positivity)]
  congr 1
  push_cast
  ring

theorem slack_vanish : Tendsto slack atTop (𝓝 0) := by
  have hx := (rate_vanish (by norm_num : (0:ℝ) < 1)).const_mul 2
  rw [mul_zero] at hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun n => (slack_pos n).le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h : (n:ℝ)^2 ≤ (2:ℝ)^Universality.scale n := by exact_mod_cast scale_square n
  unfold slack room rate
  rw [div_pow,one_pow,←mul_div_assoc,mul_one,Real.rpow_neg (by positivity),
    Real.rpow_one,←div_eq_mul_inv]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end
end Flagship.Containers.Routing.Universality.Pivot
