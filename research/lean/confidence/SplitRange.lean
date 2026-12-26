import SplitFork
import SplitOffset

/-!
# The first four ninths of every interval
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem Family.four_ninths (h : Family W w f T) (J : Finset I)
    (hu : left W w f T J ≤ m+4/9) : (J.card:ℝ) ≤ (2:ℝ)^m := by
  induction J using Finset.strongInductionOn generalizing m with
  | _ J ih =>
    by_cases hn : 1 < J.card
    case neg =>
      have hh : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hn
      exact hh.trans (one_le_pow₀ (by norm_num))
    have prior : Prior W w f T J (4/9) 1 := by
      intro R hr _ n hl
      rw [mul_one]
      exact ih R hr hl
    obtain ⟨P,Q,p,hy⟩ := h.oriented hn
    by_cases he : J ⊆ P ∪ Q
    · simpa only [mul_one] using h.whole p
        (Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he)
        prior (by norm_num) hu
    obtain ⟨i,hi,hx⟩ := not_subset.mp he
    obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr hx)
    rcases le_or_gt (extra W w f J P) (13/9) with hp|hp
    · rcases le_or_gt (extra W w f J Q) (13/9) with hq|hq
      · rcases le_total Q.card P.card with hs|hs
        · exact h.fork p prior hu hi hip hiq hp hq hs
        exact h.fork p.symm prior hu hi hiq hip hq hp hs
      exact h.offset p prior hu hi hip hiq hp hq
    exact (h.curve_step p hi hip hiq (h.curved_prior J) hy hu (by norm_num) (by norm_num)
      (by linarith)).2 (by norm_num)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
