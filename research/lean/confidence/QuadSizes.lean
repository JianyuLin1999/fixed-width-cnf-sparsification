import QuadPartner

/-!
# Admissible trace sizes on fifteen and sixteen labels below price 9/2
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

variable {A B C X Y : Finset I}

theorem Family.large_trace_size (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f Q)
    (hz : left W w f T Q < 9/2) (hS : RowAt f Q S) (h₅ : 5 ≤ S.card) :
    Q.card ≤ S.card + 8 := by
  by_contra! hn
  have ht := a.trace_partner hw hr hc ho hs hz hS h₅ (by omega) (Or.inr (by omega))
  have hu := a.below_nine_halves hw hr hc ho hz ht
  rw [card_sdiff_of_subset hS.sub.1] at hu
  omega

theorem Family.fifteen_trace (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f Q)
    (he : Q.card = 15) (hz : left W w f T Q < 9/2)
    (hS : RowAt f Q S) (h₅ : 5 ≤ S.card) :
    (S.card = 7 ∨ S.card = 8) ∧ RowAt f Q (Q \ S) := by
  have ht := a.large_trace_size hw hr hc ho hs hz hS h₅
  have hu := a.below_nine_halves hw hr hc ho hz hS
  exact ⟨by omega,a.trace_partner hw hr hc ho hs hz hS h₅ (by omega) (Or.inl (by omega))⟩

theorem Family.sixteen_trace (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f Q)
    (he : Q.card = 16) (hz : left W w f T Q < 9/2)
    (S) (hS : RowAt f Q S) : S.card ≤ 4 ∨ S.card = 8 := by
  by_contra! hn
  have h₈ := a.below_nine_halves hw hr hc ho hz hS
  have := a.large_trace_size hw hr hc ho hs hz hS hn.1
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
