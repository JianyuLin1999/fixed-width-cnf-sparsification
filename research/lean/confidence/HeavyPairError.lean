import HeavyNestSpectrum
import SpectrumUniformSecond

/-!
# A finite-time error estimate uniform in the rank

The time threshold and the error constants below use rank two only.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
open scoped FinsetFamily
open Spectrum
variable {H G : Graph ℕ} {W S E Y A B C D : Finset ℕ} {w u : ℕ → ℝ}
variable {t T x : ℝ} {k r : ℕ}

theorem pair_error {h : ℕ} (hh : 12 ≤ h) (hd : 2 ≤ 2^h)
    (ht : startTime 2 h ≤ t) (hT : 0 < T) (hu : T ≤ 1) (k : ℕ) :
    let gap := sSup (lightValues (k+2) 2 t T) - (1 - (1-exp (-t))^(k+1)*(1-exp (-(t*T))))
    0 ≤ gap ∧ gap ≤ (1-exp (-t))^k * (1-exp (-(t*T))) * exp (-t) *
      (unitConstant 1 h * exp (-(t*unitRate 2))) := by
  have hp := (active_time hh hd ht).tp
  have hx : 0 ≤ 1-exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))
  have hy : 0 < 1-exp (-(t*T)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hp hT)))
  have h₁ := box_lower hp hT.le hu 1 false
  rw [pow_one] at h₁
  have h₂ := (abs_le.mp (uniform_second (i:=1) hh hd ht hT hu false)).2
  rw [Nat.cast_one,sub_le_iff_le_add,div_le_iff₀ (mul_pos hy (exp_pos _))] at h₂
  dsimp only
  rw [light_sup hp hT hu (d:=2) (by decide) k false,pow_succ]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (pow_nonneg hx k)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (pow_nonneg hx k)]

theorem pair_uniform (ht : startTime 2 12 ≤ t) (hT : 0 < T) (hu : T ≤ 1) (k : ℕ) :
    let gap := sSup (lightValues (k+2) 2 t T) - (1 - (1-exp (-t))^(k+1)*(1-exp (-(t*T))))
    0 ≤ gap ∧ gap ≤ unitConstant 1 12 * exp (-(t*(1+unitRate 2))) := by
  have hp := (active_time (le_refl 12) (by decide : 2 ≤ 2^12) ht).tp
  have hx : 0 ≤ 1-exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))
  have hy : 0 ≤ 1-exp (-(t*T)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hT.le)))
  have h := pair_error (le_refl 12) (by decide) ht hT hu k
  refine ⟨h.1,h.2.trans ?_⟩
  rw [show -(t*(1+unitRate 2)) = -t + -(t*unitRate 2) by ring,exp_add]
  have h₀ := mul_le_one₀ (pow_le_one₀ (n:=k) hx (sub_le_self _ (exp_nonneg _)))
    hy (sub_le_self _ (exp_nonneg _))
  have h₁ := mul_nonneg (exp_nonneg (-t))
    (mul_nonneg (unitConstant_pos 1 12).le (exp_nonneg (-(t*unitRate 2))))
  linarith only [mul_le_mul_of_nonneg_right h₀ h₁]

end
end Flagship.Containers.Routing.Precision.Heavy
