import SplitCapLeast

/-!
# The aggregate estimate when the imbalance is small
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

theorem Failure.low_side (a : Failure W w f T J m) (he : (large W f J).Nonempty)
    (hu : slackWeight W w f T J ≤ 2) :
    (2 - slackWeight W w f T J) * (left W w f T J - 7 * slackWeight W w f T J) ≤
      10 * slackWeight W w f T J := by
  obtain ⟨v,hv,hm⟩ := exists_min_image (large W f J) (feed W w f J) he
  obtain ⟨D,hd,hb,hc⟩ := a.minimum_feed v hv hm
  let M := feed W w f J v
  let L := mass w (large W f J)
  let C := skewMass w f J (minor W f J)
  let t := left W w f T J
  let S := slackWeight W w f T J
  have hm₀ : 0 ≤ M := a.feed_nn v
  have hl : 0 ≤ L := sum_nonneg fun v _ => a.fam.pos v
  have hs : C ≤ S := le_trans (le_add_of_nonneg_left a.totals.1) a.split_balance
  have hk : L ≤ 2*t := by
    have hm : 0 ≤ mass w (minor W f J) := sum_nonneg fun v _ => a.fam.pos v
    unfold L t
    linarith only [a.totals.2.2.1,hm,split_mass W w f T J]
  have hg : t - 7*S ≤ L-t := by
    change skewMass w f J (minor W f J) ≤ slackWeight W w f T J at hs
    unfold L t S
    linarith only [a.minor_mass,hs,split_mass W w f T J]
  have hr : 0 ≤ 2-S := by linarith
  refine (mul_le_mul_of_nonneg_left hg hr).trans ?_
  by_cases hneg : L-t ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hr hneg).trans
      (mul_nonneg (by norm_num) a.totals.2.2.1)
  rcases le_total (4*M) (2-S) with hh|hh
  · have h₁ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hh)
    have h₂ := mul_le_mul_of_nonneg_left hk hm₀
    have h₃ := mul_le_mul_of_nonneg_right hs
      ((le_of_not_ge hneg).trans hd)
    change (2-C-4*M)*D + 2*M*L ≤ 10*C at hc
    change L-t ≤ D at hd
    change (2-S-4*M)*(L-t) ≤ _ at h₁
    change _ ≤ 10*S
    linarith only [h₁,h₂,h₃,hc,hs]
  · change M*L ≤ 5*C at hb
    change _ ≤ 10*S
    linarith only [mul_le_mul_of_nonneg_left hk hr,
      mul_le_mul_of_nonneg_right hh hl,hb,hs]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
