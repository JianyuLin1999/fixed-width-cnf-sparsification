import QuadDensity

/-!
# Complementary traces below nine halves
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

theorem Family.below_nine_halves (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T Q < 9/2)
    (hs : RowAt f Q S) : S.card ≤ 8 := by
  exact (a.count_restriction hw hr hc ho S).trans
    (at_most_eight (a.remaining hs.ne) (by linarith only [hz,a.price_drop hs]))

theorem Family.trace_partition (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f Q)
    (hz : left W w f T Q < 9/2) (hS : RowAt f Q S) (ha : RowAt f Q A)
    (hd : Disjoint S A) (h₅ : 5 ≤ S.card) (h₇ : 7 ≤ A.card) : Q = S ∪ A := by
  by_contra hn
  have h₃ : 3 ≤ left W w f T S := by
    by_contra! h
    have := a.four_below_three h
    omega
  have hx : extra W w f Q S < 3/2 := by
    linarith only [h₃,hz,left_drop (W:=W) (T:=T) (w:=w) hS (le_refl _)]
  have hu := a.below_nine_halves hw hr hc ho hz ha
  obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ Q ⊆ S ∪ A from fun h =>
    hn (Subset.antisymm h (union_subset hS.sub.1 ha.sub.1)))
  have ht : A ⊆ Q \ S := fun _ h => mem_sdiff.mpr ⟨ha.sub.1 h,fun hh => disjoint_left.mp hd hh h⟩
  obtain ⟨R,hR,_,hiR,hAR⟩ := QuadDozen.hit a ho hS hx ht h₇ hu
    (by linarith only [hz,a.price_drop ha]) (hs.sub ha.sub.1)
    (mem_sdiff.mpr ⟨hi,fun h => hi' (mem_union_left _ h)⟩)
  have hA : RowAt f R A := by
    obtain ⟨v,hv⟩ := ha.witness
    refine ⟨⟨hAR,fun h => hi' (mem_union_right _ (h hiR))⟩,ha.ne,v,?_⟩
    rw [omissions_inside hR.sub.1,hv,inter_eq_right.mpr hAR]
  have hh := a.four_below_three (J:=A)
    (by linarith only [hz,a.price_drop hR,a.price_drop hA])
  omega

theorem Family.trace_partner (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f Q)
    (hz : left W w f T Q < 9/2) (hS : RowAt f Q S) (h₅ : 5 ≤ S.card)
    (he : 6 ≤ Q.card - S.card) (hl : 7 ≤ S.card ∨ 9 ≤ Q.card - S.card) :
    RowAt f Q (Q \ S) := by
  have h₃ : 3 ≤ left W w f T S := by
    by_contra! h
    have := a.four_below_three h
    omega
  have hx : extra W w f Q S < 3/2 := by
    linarith only [h₃,hz,left_drop (W:=W) (T:=T) (w:=w) hS (le_refl _)]
  obtain ⟨A,ha,hd,h₅',h₇⟩ :
      ∃ A, RowAt f Q A ∧ Disjoint S A ∧ 5 ≤ A.card ∧ (7 ≤ S.card ∨ 7 ≤ A.card) := by
    by_contra! h
    rcases hl with ht|ht
    · have hh := a.cover hS (b:=4) (fun A ha hd => by
        exact_mod_cast (show A.card ≤ 4 by
          by_contra! t
          exact (h A ha hd t).1.not_ge ht))
      have hu : (S.card:ℝ) + 6 ≤ Q.card := by exact_mod_cast (show S.card + 6 ≤ Q.card by omega)
      linarith only [hx,hh,hu]
    have hh := a.cover hS (b:=6) (fun A ha hd => by
      exact_mod_cast (show A.card ≤ 6 by
        by_contra! t
        exact (h A ha hd (by omega)).2.not_ge t))
    have hu : (S.card:ℝ) + 9 ≤ Q.card := by exact_mod_cast (show S.card + 9 ≤ Q.card by omega)
    linarith only [hx,hh,hu]
  have eq : Q = S ∪ A := by
    rcases h₇ with h|h
    · rw [union_comm]
      exact a.trace_partition hw hr hc ho hs hz ha hS hd.symm h₅' h
    exact a.trace_partition hw hr hc ho hs hz hS ha hd h₅ h
  have : Q \ S = A := by
    ext i
    rw [eq,mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,fun t => disjoint_left.mp hd t h⟩⟩
  rwa [this]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
