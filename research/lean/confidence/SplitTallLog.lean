import SplitSpreadBound

/-!
# Frequency of a large row and its price exponent
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {t s x y p q z d T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

theorem tall_log (hx : 5/6 ≤ x) (hy : x ≤ 1) :
    -log x ≤ 2*(1-x)*log 2 := by
  have hp : 0 < x := by linarith
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at ht
  have hh : x⁻¹-1 ≤ 6/5*(1-x) := by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hp]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  exact ht.trans (hh.trans (by
    linarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (sub_nonneg.mpr hy),hy]))

theorem tall_exponent (hx : 0 < x) (hy : (2:ℝ)^m ≤ y)
    (hxy : 5*y < 12*x) (hxy' : 2*x < y) (he : x ≤ (2:ℝ)^p) :
    (m:ℝ) - 1 - 2*(1 - 2*(x/y)) ≤ p := by
  have hp : 0 < y := by linarith only [hx,hxy']
  have hf : 5/6 ≤ 2*(x/y) := by rw [←mul_div_assoc,le_div_iff₀ hp]; linarith
  have hg : 2*(x/y) ≤ 1 := by rw [←mul_div_assoc,div_le_iff₀ hp]; linarith
  have hr := tall_log hf hg
  rw [log_mul (by norm_num) (by positivity),log_div hx.ne' hp.ne'] at hr
  have hu := log_le_log hx he
  have hv := log_le_log (by positivity) hy
  rw [Real.log_rpow (by norm_num)] at hu
  rw [Real.log_pow] at hv
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [hr,hu,hv]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
