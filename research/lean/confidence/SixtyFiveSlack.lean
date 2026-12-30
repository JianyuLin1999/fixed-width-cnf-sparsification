import SixtyFiveThird
import SixtyFiveTransfer

/-!
# Applying the two-thirds bound inside a row
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Family.third_cross (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hX : RowAt f J X)
    (hd : Disjoint P Q) (hd' : Disjoint Q X) (hx : ¬X ⊆ P)
    (ha : RowAt f P A) (he : A = P ∩ X) (hn : 9 ≤ A.card)
    (hs : Separated w f P) (hy : left W w f T P < 6)
    (hS : RowAt f P S) (hdS : Disjoint A S) :
    2-extra W w f J Q ≤ 2 * (extra W w f P S - 1) := by
  obtain ⟨b,hb,hb'⟩ := ha.some_out
  have hu := a.missing_cost hq (hp.sub.1 hb) (fun h => disjoint_left.mp hd hb h)
  have h := a.third_bound hw hr hc ho (hs.sub ha.sub.1) hn
    (by linarith only [hy,a.price_drop ha]) hS ha.sub.1 hdS.symm
    (fun v hv ht => a.forced_exception hw hr hc ho hz hq hp hX hd.symm hd' hx
      ha he hn hy hS hb hb' hv ht)
  linarith only [h,hu]

/-- In the equality case a complement of size thirteen already forces a
twelve-label donor, which costs strictly more than four. -/
theorem Family.small_outside (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hX : RowAt f J X)
    (hd : Disjoint P Q) (hd' : Disjoint Q X) (hx : ¬X ⊆ P)
    (ha : RowAt f P A) (he : A = P ∩ X) (hn : 9 ≤ A.card)
    (hs : Separated w f P) (hy : left W w f T P ≤ 31/6)
    (hu : extra W w f J Q ≤ 5/3) :
    P.card ≤ A.card + 12 ∧
      (left W w f T P < 31/6 ∨ extra W w f J Q < 5/3 → P.card ≤ A.card + 8) := by
  have h₁ : extra W w f P A ≤ 7/6 := by
    linarith only [a.nine_price hw hr hc ho hn,hy,left_drop (W:=W) (w:=w) (T:=T) ha (le_refl _)]
  have d (S) (hS : RowAt f P S) (hdS : Disjoint A S) :
      2 * left W w f T S ≤ 2 * (left W w f T P - 1) - (2-extra W w f J Q) := by
    have ht := a.third_cross hw hr hc ho hz hp hq hX hd hd' hx ha he hn hs
      (by linarith only [hy]) hS hdS
    linarith only [ht,left_drop (W:=W) (w:=w) (T:=T) hS (le_refl _)]
  constructor
  · have h₂ := a.cover ha (b:=11) (by
      intro S hS hdS
      have h₃ : S.card ≤ 11 := by
        by_contra! hn'
        linarith only [d S hS hdS,hy,hu,a.twelve_separated ho (hs.sub hS.sub.1) hn']
      exact_mod_cast h₃)
    by_contra! t
    have h₃ : (A.card:ℝ) + 13 ≤ P.card := by exact_mod_cast (show A.card + 13 ≤ P.card by omega)
    linarith only [h₁,h₂,h₃]
  intro ht
  apply a.eight_outside hw hr hc ho hs ha (by linarith only [h₁])
  intro S hS hdS
  rcases ht with ht|ht <;> linarith only [ht,hy,hu,d S hS hdS]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
