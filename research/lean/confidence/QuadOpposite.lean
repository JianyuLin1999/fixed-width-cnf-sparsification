import QuadSeven
import QuadThrough
import QuadSmall

/-!
# An obstruction across disjoint rows of different sizes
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

/-- A cheap pool cannot have a large donor whose own residual price
is below nine halves. The ambient row need not have maximum size. -/
theorem Failure.dense_exclusion (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33)
    (hr₀ : RowAt f J R) (hx : extra W w f J R < 3/2)
    (hp : RowAt f J P) (hd : Disjoint R P) (hb : 13 ≤ P.card)
    (hu : left W w f T P < 9/2) : False := by
  have hs := a.separated.sub hp.sub.1
  have bound (S) (hS : RowAt f P S) : S.card ≤ 8 :=
    (a.fam.count_restriction hw hr hc ho S).trans
      (at_most_eight (a.fam.remaining hS.ne) (by linarith only [a.fam.price_drop hS,hu]))
  have small (Q) (hQ : RowAt f P Q) : Q.card ≤ 7 := by
    by_contra! t
    have he : Q.card = 8 := le_antisymm (bound Q hQ) t
    have hv (S) (hS : RowAt f Q S) : S.card ≤ 4 := by
      exact a.fam.four_below_three
        (by linarith only [a.fam.price_drop hQ,a.fam.price_drop hS,hu])
    have hm : mass w ((living W f P).filter fun v => omissions f P v ⊂ Q) < 1 := by
      rcases hb.eq_or_lt with h|h
      · exact a.fam.quad_small hw hr hc ho hs h.symm hu hQ he
      exact a.fam.thirty_pure hw hr hc ho h hu hQ he hv
    obtain ⟨l,hl,hl'⟩ := hQ.some_out
    have he' : l ∈ P \ Q := mem_sdiff.mpr ⟨hl,hl'⟩
    exact a.fam.thirty_corner ho hs hu hQ he hv hm he'
      (fun _ => a.thirty_through hn ho hp hr₀ hd.symm hx hQ he he')
  obtain ⟨i,hi⟩ := a.other_label hn hr₀ hp
  obtain ⟨U,hu',_,hiu,hm⟩ := a.fam.dense_trace hr₀ hx hp hd hi
  have he := QuadDozen.eighthalf a hn hp hu'
    (fun e => (mem_sdiff.mp hi).2 (mem_union_right _ (e.symm ▸ hiu)))
  have hQ := hu'.tri_trace hp.sub.1 (by omega) (by omega)
  have h₇ := small _ hQ
  exact a.fam.quad_seven hw hr hc ho hs (by omega) hu small hQ (by omega)
    (fun _ hl _ => a.dense_through hn ho hp hr₀ hd.symm hx hQ (by omega)
      (fun S hS => by have := small S hS; omega) hl)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
