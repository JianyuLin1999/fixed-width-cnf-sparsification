import QuadOpposite
import QuadDozen

/-!
# Cost of a sixteen-label row under the full price-six hypothesis
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

theorem Failure.sixteen_cost (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hq : RowAt f J Q) (he : Q.card = 16) : 3/2 ≤ extra W w f J Q := by
  by_contra! hx
  have hu := fun P (hp : RowAt f J P) (hd : Disjoint Q P) => a.donor_low hn hz hq he hp hd
  refine a.quad_dozen hw hr hc ho hn hz hq he hx ?_ hu
  intro P hp hd
  by_contra! hb
  exact a.dense_exclusion hw hr hc ho hn hq hx hp hd hb (hu P hp hd)

theorem Failure.sixteen_short (a : Failure W w f T J 5) (hn : J.card = 33)
    (hr : R ⊆ J) (he : R.card ≤ 16) :
    mass w ((living W f J).filter fun v => omissions f J v ⊂ R) < 1 := by
  have ht : (J \ R).card = 33 - R.card := by rw [card_sdiff_of_subset hr,hn]
  have hu := a.fam.mono (show (living W f J).filter (fun v => omissions f J v ⊂ R) ⊆
      core W f (J \ R) \ core W f J from by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw,hp⟩ := mem_filter.mp hv
    obtain ⟨j,hj⟩ := hp.ne
    refine mem_sdiff.mpr ⟨mem_core.mpr ⟨hw,fun i hi => ?_⟩,
      fun h => (mem_omissions.mp hj).2 (core_in (mem_omissions.mp hj).1 h)⟩
    exact by_contra fun h => (mem_sdiff.mp hi).2
      (hv'.1 (mem_omissions.mpr ⟨(mem_sdiff.mp hi).1,h⟩)))
  by_contra! h
  have hx : left W w f T (J \ R) ≤ left W w f T J - (1:ℕ) := by
    have h₁ : 1 ≤ extra W w f J (J \ R) := h.trans hu
    unfold left
    push_cast
    linarith only [h₁,extra_add (W:=W) (w:=w) (f:=f) (show J \ R ⊆ J from sdiff_subset)]
  have hs := a.prior (by decide : 0 < 1) sdiff_subset (card_pos.mp (by omega)) hx
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
