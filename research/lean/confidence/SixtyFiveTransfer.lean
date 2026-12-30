import SixtyFiveCross
import SixtyFiveExterior
import SixtyFiveMeasure

/-!
# Transfer of a cheap pool to a disjoint row with twenty-five labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

/-- A cheap pool inside Q cannot have more than eight exterior labels
if every donor has residual price below four. -/
theorem Family.eight_outside (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f Q)
    (ha : RowAt f Q A) (hx : extra W w f Q A < 3/2)
    (hl : ∀ S, RowAt f Q S → Disjoint A S → left W w f T S < 4) :
    Q.card ≤ A.card + 8 := by
  by_contra! hn
  have bound (S) (hS : RowAt f Q S) (hd : Disjoint A S) : S.card ≤ 8 :=
    (a.count_restriction hw hr hc ho S).trans (at_most_eight (a.remaining hS.ne) (hl S hS hd))
  have small (S) (hS : RowAt f Q S) (hd : Disjoint A S) : S.card ≤ 6 := by
    by_contra! he
    have hu := bound S hS hd
    have hm := a.seven_or_eight ho (hs.sub hS.sub.1) he hu (hl S hS hd)
    obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬Q ⊆ A ∪ S by
      intro h
      have := (card_le_card h).trans (card_union_le _ _)
      omega)
    obtain ⟨R,hR,hR',hiR,hsub⟩ := hm.extend a ha hx hS.sub.1 hd
      (mem_sdiff.mpr ⟨hi,fun t => hi' (mem_union_left _ t)⟩)
    have ht : RowAt f R S := by
      obtain ⟨v,hv⟩ := hS.witness
      refine ⟨⟨hsub,fun h => hi' (mem_union_right _ (h hiR))⟩,hS.ne,v,?_⟩
      rw [omissions_inside hR.sub.1,hv,inter_eq_right.mpr hsub]
    have := a.four_below_three (J:=S) (by linarith only [hl R hR hR',a.price_drop ht])
    omega
  have h := a.cover ha (b:=6) (fun S hS hd => by exact_mod_cast small S hS hd)
  have ht : (A.card:ℝ) + 9 ≤ Q.card := by exact_mod_cast (show A.card + 9 ≤ Q.card by omega)
  linarith only [h,hx,ht]

theorem Family.half_disjoint (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hX : RowAt f J X)
    (hd : Disjoint P Q) (hd' : Disjoint P X)
    (hxQ : ¬X ⊆ Q)
    (ha : RowAt f Q A) (he : A = Q ∩ X)
    (hn : 9 ≤ A.card) (hb : HalfSample f A) (hy : left W w f T Q < 6)
    (hs : RowAt f Q S) (hdS : Disjoint A S) :
    2-extra W w f J P ≤ extra W w f Q S - 1 := by
  by_contra! hl
  obtain ⟨b,hb',hb''⟩ := ha.some_out
  have h₀ : b ∉ P := fun h => disjoint_left.mp hd h hb'
  obtain ⟨v,hv,ht,hsub⟩ := hb.capture_sum a hs ha.sub.1 hdS.symm
    (U:=pool W f J P ∩ f b) (by linarith only [a.missing_cost hp (hq.sub.1 hb') h₀,hl])
  exact ht (a.forced_exception hw hr hc ho hz hp hq hX hd hd' hxQ ha he hn
    hy hs hb' hb'' hv hsub)

/-- No maximality or ordering of the two row sizes is needed. -/
theorem Family.transfer_twenty_five (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hk : k ∈ J \ (P ∪ Q)) (hs : Separated w f Q)
    (hx : extra W w f J P < 3/2) (hn : 25 ≤ Q.card) : 11/2 ≤ left W w f T Q := by
  by_contra! hy
  have hb : (25:ℝ) ≤ Q.card := by exact_mod_cast hn
  have hg : 1/2 ≤ 2-extra W w f J P := by linarith only [hx]
  have hk' : k ∈ J \ (Q ∪ P) := by rw [union_comm];exact hk
  obtain ⟨X,hX,hd',hkX,ha,he,hc'⟩ := a.exterior_trace hw hr hc ho hz hq hp hd.symm hk'
    (by omega) (d:=12) (by
      push_cast
      linarith only [hb,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) Q.card)])
  have hxQ : ¬ X ⊆ Q := fun h => (mem_sdiff.mp hk).2 (mem_union_right _ (h hkX))
  let A := Q ∩ X
  have hu : left W w f T A < 9/2 := by linarith only [a.price_drop ha,hy]
  have hb := a.balance_thirteen hw hr hc ho (hs.sub ha.sub.1) he hu
  have hl := a.nine_price hw hr hc ho (A:=A) (by unfold A;omega)
  have hx' : extra W w f Q A < 3/2 := by
    linarith only [hl,hy,left_drop (W:=W) (T:=T) (w:=w) ha (le_refl _)]
  have ht := a.eight_outside hw hr hc ho hs ha hx' (by
    intro S hS hdS
    have hd₁ := a.half_disjoint hw hr hc ho hz hp hq hX hd hd' hxQ ha rfl
      (by omega) hb (by linarith only [hy]) hS hdS
    linarith only [hd₁,hy,hx,left_drop (W:=W) (T:=T) (w:=w) hS (le_refl _)])
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
