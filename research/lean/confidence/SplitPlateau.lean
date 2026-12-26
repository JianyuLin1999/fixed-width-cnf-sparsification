import SplitEdges

/-!
# A uniform interval of length two fifths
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

theorem Family.plateau (h : Family W w f T) (J : Finset I)
    (hu : left W w f T J ≤ m+2/5) : (J.card:ℝ) ≤ (2:ℝ)^m := by
  induction J using Finset.strongInductionOn generalizing m with
  | _ J ih =>
    by_cases hn : 1 < J.card
    case neg =>
      have hh : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hn
      exact hh.trans (one_le_pow₀ (by norm_num))
    have prior : Prior W w f T J (2/5) 1 := by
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
    by_cases hs : 7/5 < extra W w f J P
    · exact (h.across p hi hip hiq (h.prior J) hy hu (by norm_num) (by norm_num)
        (by linarith)).2 le_rfl
    have hp := h.step p.symm hi hiq hip prior (by norm_num) zero_le_one
      (m:=m) (k:=0) (by norm_num; linarith [h.price_drop p.first])
    simp only [pow_zero,div_one,mul_one] at hp
    rcases le_or_gt (extra W w f J Q) (7/5) with hb|hb
    · have hq := h.step p hi hip hiq prior (by norm_num) zero_le_one
        (m:=m) (k:=0) (by norm_num;linarith [h.price_drop p.second])
      simp only [pow_zero,div_one,mul_one] at hq
      exact (h.sides p).trans (low_pair (by positivity) (by positivity)
        (le_of_not_gt hs) hb hp.2 hq.2)
    exact (h.sides p).trans (mixed_pair (by positivity) (le_of_not_gt hs)
      hp.1 (h.thin p hi hip hiq hu hb))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
