import SeventeenSpectrum

/-!
# Strict price above four on twelve separated labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

theorem Family.twelve_separated (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f J) (hp : 12 ≤ J.card) : 4 < left W w f T J := by
  by_contra! hu
  have hn : (12:ℝ) ≤ J.card := by exact_mod_cast hp
  have h₅ : rareRows W f J 5 := by
    intro v hv
    have hr := (mem_filter.mp hv).2
    by_contra! hh
    linarith only [a.six_separated ho (hs.sub hr.sub.1) hh,a.price_drop hr,hu]
  have h₄ : rareRows W f J 4 := by
    intro v hv
    have hr := (mem_filter.mp hv).2
    have hb : ((omissions f J v).card:ℝ) ≤ 5 := by exact_mod_cast h₅ v hv
    have ht := h₅.pool a ho hr
    push_cast at ht
    exact a.four_below_three (by
      linarith only [hn,hb,ht,hu,left_drop (W:=W) (w:=w) (T:=T) hr (le_refl _)])
  have h₂ : rareRows W f J 2 := by
    intro v hv
    have hr := (mem_filter.mp hv).2
    have ht := h₄.drop a ho hr (by decide) (by omega : 3 * 4 ≤ J.card)
    push_cast at ht
    by_contra! hh
    linarith only [a.three_strict ho (hs.sub hr.sub.1) hh,ht,hu]
  have h₁ : rareRows W f J 1 := by
    intro v hv
    have hr := (mem_filter.mp hv).2
    have ht := h₂.drop a ho hr (by decide) (by omega : 4 * 2 ≤ J.card)
    push_cast at ht
    exact a.cut_base (hs.sub hr.sub.1) (by linarith only [ht,hu])
  linarith only [h₁.one_strict a ho hs (by omega),hn,hu]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
