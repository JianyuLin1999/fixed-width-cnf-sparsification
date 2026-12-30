import SixtyFiveUnique

/-!
# Exclusion of a pool below three halves
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Family.no_cheap_large (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J ≤ 20/3)
    (hn : 65 ≤ J.card) (hs : Separated w f J)
    (hp : RowAt f J P) (h₁ : 25 ≤ P.card) (h₂ : P.card ≤ 32)
    (hq : RowAt f J Q) (hd : Disjoint P Q) (h₃ : 23 ≤ Q.card)
    (hm : ∀ Y, RowAt f J Y → Disjoint P Y → Y.card ≤ Q.card)
    (hx : extra W w f J P < 3/2) : False := by
  have hz' : left W w f T J < 7 := by linarith only [hz]
  obtain ⟨k,hk⟩ := a.outside_two hw hr hc ho hz' hn hq hp
  have hl : (23:ℝ) ≤ Q.card := by exact_mod_cast h₃
  have hy : 3/2 ≤ extra W w f J Q := by
    by_contra! t
    have hu := a.transfer_twenty_five hw hr hc ho hz' hq hp hd.symm hk
      (hs.sub hp.sub.1) t h₁
    have he : 5/6 ≤ 2-extra W w f J P := by
      linarith only [hu,hz,left_drop (W:=W) (w:=w) (T:=T) hp (le_refl _)]
    obtain ⟨_,_,_,_,_,hu',hu''⟩ := a.exterior_trace hw hr hc ho hz' hq hp hd.symm
      hk (by omega) (d:=16) (by
        push_cast
        linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) Q.card),hl])
    omega
  have hy' : left W w f T Q ≤ 31/6 := by
    linarith only [hy,hz,left_drop (W:=W) (w:=w) (T:=T) hq (le_refl _)]
  have he : 1/2 ≤ 2-extra W w f J P := by linarith only [hx]
  obtain ⟨X,hX,hd',hkX,hA,hl',hu⟩ := a.exterior_trace hw hr hc ho hz' hq hp hd.symm
    hk (by omega) (d:=11) (by
      push_cast
      linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) Q.card),hl])
  have hx' : ¬X ⊆ Q := fun g => (mem_sdiff.mp hk).2 (mem_union_left _ (g hkX))
  have ht := (a.small_outside hw hr hc ho hz' hq hp hX hd.symm hd' hx' hA rfl
    (by omega) (hs.sub hq.sub.1) hy' (by linarith only [hx])).2
      (Or.inr (by linarith only [hx]))
  have hb := a.balance_thirteen hw hr hc ho (hs.sub (hA.sub.1.trans hq.sub.1))
    (by omega) (by linarith only [hy',a.price_drop hA])
  have hh := a.common_extension hw hr hc ho hz' hp hq hX hd hd' hx' hA rfl
    (by omega) hm hb hx
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
