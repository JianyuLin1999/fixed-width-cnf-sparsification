import SpectrumRebate
import PeakOptimal

/-!
# Interpolation with the exact probability of hitting the singleton set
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

omit [DecidableEq V] in
theorem survival_max (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (H : Graph V) (W : Finset V) :
    survive H W w t ≤ 1 := by
  refine le_trans ?_ (Profile.fixed W w t 1).le
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  unfold okay
  split <;> norm_num

theorem interpolate (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hT : 0 ≤ T) (hs : S ⊆ W)
    (ho : survive (outside H S) (W \ S) w t ≤ exp (-(t*max 0 (T-mass w S))))
    (hb : ∀ v ∈ S, survive (branch H S v) (W \ S) w t ≤ b) (hn : 0 ≤ b) :
    survive H W w t ≤ exp (-(t*T)) + (1-exp (-(t*T)))*b := by
  have h₀ := mixture hw ht hs ho (fun v hv => le_min (hb v hv) (survival_max hw ht _ _))
  have hi : min b 1 ≤ 1 := min_le_right _ _
  have hs₀ := sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht (mass_nn hw S))))
  have hh := mul_le_mul_of_nonneg_left (min_le_left b 1) hs₀
  change survive H W w t ≤ exp (-(t*mass w S))*_ + (1-exp (-(t*mass w S)))*min b 1 at h₀
  rcases le_total (mass w S) T with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),←exp_add,
      show -(t*mass w S)+ -(t*(T-mass w S)) = -(t*T) by ring] at h₀
    linarith only [h₀,hh,mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h ht))) hn]
  rw [max_eq_left (sub_nonpos.mpr h),mul_zero,neg_zero,exp_zero,mul_one] at h₀
  have hc := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h ht))
  linarith only [h₀,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left (min_le_left b 1)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hT))))]

end
end Flagship.Containers.Routing.Precision.Spectrum
