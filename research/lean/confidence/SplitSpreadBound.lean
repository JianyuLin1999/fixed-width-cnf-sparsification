import SplitSpreadSlope
import SplitSpreadStep

/-!
# A joint bound for arbitrary real unit families
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- A deficit in varying weight gives a strict saving over the binary
bound. No separation, grid, or positivity assumption is required. -/
theorem Family.spread (h : Family W w f T) (J : Finset I) :
    (J.card:ℝ) ≤ (2:ℝ)^(left W w f T J -
      (2*left W w f T J - mass w (living W f J))/12) := by
  change (J.card:ℝ) ≤ (2:ℝ)^(spreadPrice W w f T J)
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hc : 1 < J.card
    case neg =>
      by_cases he : J.Nonempty
      · have hu : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
        refine hu.trans (Real.one_le_rpow (by norm_num) ?_)
        have hl : 0 ≤ mass w (living W f J) := sum_nonneg fun v _ => h.pos v
        unfold spreadPrice
        linarith [h.remaining he]
      simp only [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
      positivity
    obtain ⟨P,Q,p,hy⟩ := h.oriented hc
    by_cases he : J ⊆ P ∪ Q
    · have hu := Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he
      have hn := card_union_of_disjoint p.apart
      rw [hu] at hn
      rw [hn,Nat.cast_add]
      exact spread_pair (h.gain p.first) (h.gain p.second)
        (show 0 ≤ mass w (bloc W f J P) from sum_nonneg fun v _ => h.pos v)
        (show 0 ≤ mass w (bloc W f J Q) from sum_nonneg fun v _ => h.pos v)
        ((ih P p.first.sub).trans (Real.rpow_le_rpow_of_exponent_le
          (by norm_num) (h.spread_drop p.first)))
        ((ih Q p.second.sub).trans (Real.rpow_le_rpow_of_exponent_le
          (by norm_num) (h.spread_drop p.second)))
        (h.spread_count p.symm ih) (h.spread_count p ih)
    obtain ⟨i,hi,ho⟩ := not_subset.mp he
    obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr ho)
    have ha := (ih P p.first.sub).trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (h.spread_step p.first (le_refl (extra W w f J P))))
    have hb := (ih Q p.second.sub).trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (h.spread_step p.second hy))
    refine (h.sides p).trans (discount_strict le_rfl (by norm_num)
      (h.gain p.first) ha hb (h.loss p hi hip hiq (by positivity) ?_))
    exact fun _ hr => h.spread_trace p.second hy ih hr

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
