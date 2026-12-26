import DelayPower

/-!
# A uniform additive loss depending only on rank
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

open Erasure (scale_pos)

def allowance (r : ℕ) := 64 * Erasure.scale r

omit [DecidableEq V] in
theorem third (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r) (h₁ : 1 ≤ r)
    (hT : 0 ≤ T) (hc : Costly H w T) (hs : Erasure.scale r ≤ s) :
    survive H W w s ≤ exp (-(s*T/3)) := by
  have he : 1/3 ≤ Erasure.coefficient (5/12) r s := le_max_left _ _
  refine (Erasure.full_weight hw hr h₁ hs hT hc).trans (exp_le_exp.mpr ?_)
  have hp := (scale_pos r).trans_le hs
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ s*T by positivity)]

theorem advance (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r) (h₁ : 1 ≤ r)
    (hT : 0 ≤ T) (hc : Costly H w T) (ht : 0 ≤ t) :
    survive H W w (t+96*Erasure.scale r) ≤ exp (-((t+32*Erasure.scale r)*T)) := by
  refine (power_shift hw hr hc (le_refl _) ht).trans ?_
  have hx := (scale_pos r).le
  have hn : 0 ≤ survive H W w (Erasure.scale r) := by
    simpa [survive] using mass_nonneg hw hx H W ∅
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hn (third hw hr h₁ hT hc le_rfl) 96) (exp_pos _).le).trans ?_
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  push_cast
  exact le_of_eq (by ring)

theorem weighted (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r) (h₁ : 1 ≤ r)
    (hT : 0 ≤ T) (hc : Costly H w T) (ht : 0 ≤ t) :
    survive H W w t ≤ exp (-((t-allowance r)*T)) := by
  have hn := scale_pos r
  unfold allowance
  by_cases ha : 96*Erasure.scale r ≤ t
  · have he := advance hw hr h₁ hT hc (sub_nonneg.mpr ha)
    rwa [sub_add_cancel,show t-96*Erasure.scale r+32*Erasure.scale r = t-64*Erasure.scale r by ring] at he
  by_cases hb : Erasure.scale r ≤ t
  · apply (third hw hr h₁ hT hc hb).trans
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge ha) hT]
  apply le_trans _ (one_le_exp_iff.mpr (neg_nonneg.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith : t-64*Erasure.scale r ≤ 0) hT)))
  rw [survive,←Profile.fixed W w t 1]
  exact Profile.monotone ht (fun v _ => hw v) (fun _ _ => by unfold okay; split <;> norm_num)

end
end Flagship.Containers.Routing.Delay
