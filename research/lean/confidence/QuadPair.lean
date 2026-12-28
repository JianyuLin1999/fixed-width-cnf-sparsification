import QuadSixteen
import QuadPairSizes

/-!
# Any cheap pool forces disjoint cheap rows of sizes fifteen and at least fourteen
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

theorem Failure.cheap_pair (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hr₀ : RowAt f J R) (hx : extra W w f J R < 3/2) :
    ∃ P Q, RowAt f J P ∧ RowAt f J Q ∧ Disjoint P Q ∧ P.card = 15 ∧
      (Q.card = 14 ∨ Q.card = 15) ∧
      extra W w f J P < 3/2 ∧ extra W w f J Q < 3/2 := by
  obtain ⟨P,hp,hxP,hb⟩ :
      ∃ P, RowAt f J P ∧ extra W w f J P < 3/2 ∧ 14 ≤ P.card := by
    by_cases h : 14 ≤ R.card
    · exact ⟨R,hr₀,hx,h⟩
    obtain ⟨P,hp,hd,hb⟩ : ∃ P, RowAt f J P ∧ Disjoint R P ∧ 14 ≤ P.card := by
      by_contra! hh
      have h₁ := a.fam.cover hr₀ (b:=13) fun S hS hD => by
        exact_mod_cast Nat.le_of_lt_succ (hh S hS hD)
      have h₂ : (R.card:ℝ) ≤ 13 := by exact_mod_cast (show R.card ≤ 13 by omega)
      rw [hn] at h₁
      push_cast at h₁
      linarith only [hx,h₁,h₂]
    exact ⟨P,hp,a.cheap_transfer hw hr hc ho hn hz hr₀ hx hp hd (by omega),hb⟩
  have hp' := a.fifteen_bound hw hr hc ho hn hz hp
  obtain ⟨Q,hq,hd,he⟩ : ∃ Q, RowAt f J Q ∧ Disjoint P Q ∧ 13 ≤ Q.card := by
    by_contra! hh
    have h₁ := a.fam.cover hp (b:=12) fun S hS hD => by
      exact_mod_cast Nat.le_of_lt_succ (hh S hS hD)
    have h₂ : (P.card:ℝ) ≤ 15 := by exact_mod_cast hp'
    rw [hn] at h₁
    push_cast at h₁
    linarith only [hxP,h₁,h₂]
  have hxQ := a.cheap_transfer hw hr hc ho hn hz hp hxP hq hd he
  have hq' := a.fifteen_bound hw hr hc ho hn hz hq
  obtain ⟨hq₀,hh⟩ := a.pair_sizes hw hr hc ho hn hz hp hxP hb hq hd he hxQ
  by_cases h : P.card = 15
  · exact ⟨P,Q,hp,hq,hd,h,by omega,hxP,hxQ⟩
  exact ⟨Q,P,hq,hp,hd.symm,by omega,by omega,hxQ,hxP⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
