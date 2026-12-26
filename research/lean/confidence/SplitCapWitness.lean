import SplitCapBalance

/-!
# The imbalance of disjoint small witnesses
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

theorem Failure.feed_nn (a : Failure W w f T J m) (v : V) :
    0 ≤ feed W w f J v :=
  sum_nonneg fun u _ => mul_nonneg (a.fam.pos u) (by unfold freq; positivity)

theorem Failure.minor_side (a : Failure W w f T J m)
    (ha : A ⊆ minor W f J ∩ pool W f J (omissions f J v₀))
    (hA : 1 ≤ mass w A) :
    1 ≤ skewMass w f J A + 2 * feed W w f J v₀ := by
  have hl : (∑ u ∈ A, w u * freq f J u) ≤ feed W w f J v₀ :=
    sum_le_sum_of_subset_of_nonneg ha fun u _ _ =>
      mul_nonneg (a.fam.pos u) (by unfold freq; positivity)
  have he : skewMass w f J A + 2 * (∑ u ∈ A, w u * freq f J u) = mass w A := by
    rw [skewMass,mass,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [hl,he,hA]

theorem Failure.two_sides (a : Failure W w f T J m)
    (ha : A ⊆ minor W f J ∩ pool W f J (omissions f J v₀))
    (hb : B ⊆ minor W f J ∩ pool W f J (omissions f J u₀))
    (hA : 1 ≤ mass w A) (hB : 1 ≤ mass w B) (hd : Disjoint A B) :
    2 ≤ skewMass w f J (minor W f J) + 2 * feed W w f J v₀ + 2 * feed W w f J u₀ := by
  have he : skewMass w f J A + skewMass w f J B ≤ skewMass w f J (minor W f J) := by
    rw [skewMass,skewMass,←sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (ha.trans inter_subset_left) (hb.trans inter_subset_left))
        fun _ hv _ => a.balanced (mem_sdiff.mp hv).1
  linarith only [he,a.minor_side ha hA,a.minor_side hb hB]

theorem Failure.totals (a : Failure W w f T J m) :
    0 ≤ skewMass w f J (large W f J) ∧
    0 ≤ skewMass w f J (minor W f J) ∧
    0 ≤ slackWeight W w f T J ∧ slackWeight W w f T J < 12 := by
  have hb : 0 ≤ skewMass w f J (large W f J) :=
    sum_nonneg fun _ hv => a.balanced (mem_filter.mp hv).1
  have hs : 0 ≤ skewMass w f J (minor W f J) :=
    sum_nonneg fun _ hv => a.balanced (mem_sdiff.mp hv).1
  exact ⟨hb,hs,(add_nonneg hb hs).trans a.split_balance,by linarith only [a.below,a.cap]⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
