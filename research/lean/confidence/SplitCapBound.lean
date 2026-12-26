import SplitCapUpper
import SplitCapLower
import SplitWidthGraph

/-!
# A uniform cutoff independent of the denominator
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem cap_arithmetic {L z s : ℝ}
    (hl : 2*z ≤ L+7*s) (hs : s < 12)
    (hb : L*(s-1) ≤ 120*s) (hc : s ≤ 2 → (2-s)*(z-7*s) ≤ 10*s) :
    z < 138 := by
  by_contra! hz
  rcases le_total s (37/20) with ha|ha
  · have h₁ : 3/20 ≤ 2-s := by linarith
    have h₂ : 125 ≤ z-7*s := by linarith
    linarith only [ha,hc (by linarith),mul_le_mul h₁ h₂ (by norm_num) (by linarith)]
  · have h₁ : 276-7*s ≤ L := by linarith
    linarith only [ha,hb,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ s-1 by linarith),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hs.le)]

theorem Failure.cutoff (a : Failure W w f T J m) : m ≤ 137 := by
  have hl : 2*left W w f T J ≤ mass w (large W f J) + 7*slackWeight W w f T J := by
    linarith only [a.totals.1,a.split_balance,a.minor_mass,split_mass W w f T J]
  have hs := a.totals.2.2.2
  have hu : left W w f T J < 138 := by
    by_cases he : (large W f J).Nonempty
    · exact cap_arithmetic hl hs a.aggregate (a.low_side he)
    rw [not_nonempty_iff_eq_empty.mp he,mass,sum_empty] at hl
    linarith only [hl,hs]
  have hm : (m:ℝ) < 138 := a.left_gt.trans hu
  have : m < 138 := by exact_mod_cast hm
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
