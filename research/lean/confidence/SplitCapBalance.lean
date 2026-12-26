import SplitCapMass
import SplitWidthMinimal
import SplitSpreadBound

/-!
# Splitting the imbalance and bounding the available slack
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

def slackWeight (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ)
    (J : Finset I) : ℝ := 2*left W w f T J - mass w (living W f J)

theorem Failure.below (a : Failure W w f T J m) :
    (m:ℝ) < left W w f T J - slackWeight W w f T J / 12 := by
  have hh : (2:ℝ)^(m:ℝ) < J.card := by
    rw [Real.rpow_natCast]
    exact a.many
  exact lt_of_not_ge fun hn => not_lt.mpr ((a.fam.spread J).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn)) hh

theorem Failure.balanced (a : Failure W w f T J m) (hv : v₀ ∈ living W f J) :
    0 ≤ w v₀ * (1 - 2*freq f J v₀) := by
  refine mul_nonneg (a.fam.pos _) (sub_nonneg.mpr ?_)
  rw [freq,←mul_div_assoc,div_le_iff₀ a.labels,one_mul]
  exact (a.row_half (mem_filter.mp hv).2).le

theorem Failure.split_balance (a : Failure W w f T J m) :
    skewMass w f J (large W f J) + skewMass w f J (minor W f J) ≤
      slackWeight W w f T J := by
  unfold skewMass minor
  rw [add_comm,sum_sdiff (show large W f J ⊆ living W f J from filter_subset _ _)]
  exact a.cost_balance

theorem Failure.minor_mass (a : Failure W w f T J m) :
    mass w (minor W f J) ≤ 6 * skewMass w f J (minor W f J) := by
  rw [mass,skewMass,mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hv
  have hf : freq f J v ≤ 5/12 := by
    rw [freq,div_le_iff₀ a.labels]
    have he : 12*((omissions f J v).card:ℝ) ≤ 5*J.card :=
      le_of_not_gt fun he => hn (mem_filter.mpr ⟨hl,he⟩)
    linarith
  linarith only [mul_le_mul_of_nonneg_left hf (a.fam.pos v)]

theorem split_mass (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ) (J : Finset I) :
    mass w (large W f J) + mass w (minor W f J) + slackWeight W w f T J =
      2*left W w f T J := by
  have hs : large W f J ⊆ living W f J := filter_subset _ _
  unfold slackWeight minor mass
  rw [add_comm (∑ v ∈ large W f J, w v),sum_sdiff hs]
  ring

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
