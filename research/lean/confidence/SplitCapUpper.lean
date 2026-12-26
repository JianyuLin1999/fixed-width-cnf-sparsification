import SplitCapWitness
import SplitTallBound
import SplitSpreadSupply

/-!
# The aggregate estimate when the imbalance is large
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

theorem Failure.aggregate (a : Failure W w f T J m) :
    mass w (large W f J) * (slackWeight W w f T J - 1) ≤
      120 * slackWeight W w f T J := by
  let L := large W f J
  let q (v : V) := mass w (largeOpp W f J (omissions f J v))
  let p (v : V) := mass w (bloc W f J (omissions f J v))
  have hp : (∑ v ∈ L, w v * q v) ≤ ∑ v ∈ L, w v * p v := a.tall_pair
  have hf : (∑ v ∈ L, w v) - (∑ v ∈ L, w v * q v) ≤
      2 * ∑ v ∈ L, w v * feed W w f J v := by
    rw [←sum_sub_distrib,mul_sum]
    refine sum_le_sum fun v hv => ?_
    change w v - w v * mass w (largeOpp W f J (omissions f J v)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (a.supply hv) (a.fam.pos v)]
  have hg : mass w L * (slackWeight W w f T J - 1) ≤
      12*(∑ v ∈ L, w v) - 11*(∑ v ∈ L, w v * q v) - (∑ v ∈ L, w v * p v) +
        24*skewMass w f J L := by
    rw [mass,sum_mul,skewMass,mul_sum,mul_sum,mul_sum,
      ←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    unfold slackWeight q p freq
    linarith only [mul_le_mul_of_nonneg_left (a.tall hv) (a.fam.pos v)]
  have hr : (∑ v ∈ L, w v * feed W w f J v) ≤ 5 * skewMass w f J (minor W f J) :=
    a.feed_sum
  have he : skewMass w f J L + skewMass w f J (minor W f J) ≤
      slackWeight W w f T J := a.split_balance
  have hl : 0 ≤ skewMass w f J L := a.totals.1
  change mass w L * (slackWeight W w f T J - 1) ≤ _
  linarith only [hp,hf,hg,hr,he,hl]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
