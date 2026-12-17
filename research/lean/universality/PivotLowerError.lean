import PivotThin

/-!
# Asymptotic error of the two-vertex calculation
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


def correction (n Δ : ℕ) :=
  2*((2:ℝ)^(Δ+1)+2) * (Real.log n * fade n Δ) + fade n Δ

theorem correction_zero (Δ : ℕ) :
    Tendsto (fun n => correction n Δ) atTop (𝓝 0) := by
  have ha := decay_pos (Nat.succ_pos Δ)
  have h : Tendsto (fun n : ℕ => Real.log n * fade n Δ) atTop (𝓝 0) := by
    refine ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [fade,rate,Real.rpow_neg (by positivity : (0:ℝ) ≤ n),div_eq_mul_inv]
  simpa only [correction,mul_zero,zero_add] using
    (h.const_mul (2*((2:ℝ)^(Δ+1)+2))).add (fade_zero Δ)

theorem exposure_bound (hn : Δ+1 ≤ n) (hΔ : 2 ≤ Δ)
    (he : 0 < ε) (he' : ε < 1)
    (hp : 0 ≤ p) (hp' : p ≤ (1-ε)*critical n Δ) :
    exposure n Δ p ≤ (1-ε)*Real.log n := by
  have hn' : 0 < n := by omega
  have hv : 0 < (n-1).choose Δ := Nat.choose_pos (by omega)
  have h₀ : 0 < (Δ+1).choose 2 := Nat.choose_pos (by omega)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hp' _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow,crit_pow hn' hΔ]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one (sub_nonneg.mpr he'.le)
      (by linarith) h₀.ne') (mean_nn hn' Δ)) (Nat.cast_nonneg _)).trans_eq ?_
  unfold meanUnit
  field_simp

theorem correction_ge (hn : 0 < n) (hp : 0 ≤ p)
    (h₁ : p^((Δ+1).choose 2) ≤ fade n Δ)
    (h₂ : (n:ℝ)^(Δ-1) * p^((Δ+1).choose 2) ≤ fade n Δ)
    (h₃ : exposure n Δ p ≤ Real.log n) :
    dependence n Δ (overlapError n Δ) p ≤ correction n Δ := by
  have hh : 0 ≤ exposure n Δ p := by unfold exposure;positivity
  have h₄ : 0 < fade n Δ := rate_pos hn _
  have h₅ : 0 ≤ Real.log n := hh.trans h₃
  unfold dependence overlapError correction
  linarith [mul_le_mul_of_nonneg_right h₁ hh,
    mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ ((2:ℝ)^(Δ+1)+2) * fade n Δ)]

end
end Flagship.Containers.Routing.Universality.Pivot
