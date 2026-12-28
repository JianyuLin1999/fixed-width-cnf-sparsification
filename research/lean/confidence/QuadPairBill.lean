import QuadPairForce

/-!
# Counting the labels outside a row with an eight-trace
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open QuadDozen

theorem Failure.cheap_transfer (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hq : RowAt f J Q) (hx : extra W w f J Q < 3/2) (hp : RowAt f J P)
    (hd : Disjoint Q P) (hb : 13 ≤ P.card) : extra W w f J P < 3/2 := by
  by_contra! h
  exact a.dense_exclusion hw hr hc ho hn hq hx hp hd hb
    (by linarith only [hz,left_drop (T:=T) hp h])

/-- The exterior set of a row witnessing an eight-trace determines the
only possible large donor. Repeating any label outside that donor bounds
the two cardinalities. -/
theorem Failure.pair_bill (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hp : RowAt f J P) (hx : extra W w f J P < 3/2) (hb : 13 ≤ P.card)
    (hq : RowAt f J Q) (hd : Disjoint P Q) (he : 13 ≤ Q.card)
    (hu : RowAt f J R) (hu' : Disjoint Q R)
    (hg : (P ∩ R).card = 8) (hk : (R \ P).Nonempty) :
    42 < 2 * P.card + Q.card := by
  have unique (S) (hS : RowAt f J S) (hD : Disjoint P S) (h : 13 ≤ S.card) : Q = S := by
    have h₁ := a.cheap_transfer hw hr hc ho hn hz hp hx hS hD h
    have h₂ := a.eight_saturates hn hS h₁ hp hD.symm hb hu hg hk
    have hsub : Q ⊆ S := by
      intro i hi
      by_contra h₃
      have h₄ := h₂ (mem_sdiff.mpr ⟨hq.sub.1 hi,fun t => (mem_union.mp t).elim
        (fun h' => disjoint_left.mp hd h' hi) h₃⟩)
      exact disjoint_left.mp hu' hi h₄
    by_contra hne
    have ht := eighthalf a hn hq hS hne
    rw [inter_eq_left.mpr hsub] at ht
    omega
  obtain ⟨i,hi⟩ := a.other_label hn hp hq
  have hi' : i ∈ J \ P := mem_sdiff.mpr
    ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)⟩
  have hh := QuadDozen.bill a.fam hp (Subset.rfl : J \ P ⊆ J \ P) (empty_subset _) hi'
    (b:=Q.card) (c:=Q.card-12) (by
      intro S hS hD
      rw [empty_inter,card_empty,inter_eq_right.mpr (contained hS hD)]
      by_cases hs : 13 ≤ S.card
      · have hiS : i ∉ S := fun h => (mem_sdiff.mp hi).2
          (mem_union_right _ ((unique S hS hD hs).symm ▸ h))
        rw [if_neg hiS,unique S hS hD hs]
        omega
      split <;> omega)
  have hc : (0:ℝ) < Q.card := by exact_mod_cast card_pos.mpr hq.ne
  rw [card_sdiff_of_subset hp.sub.1,card_empty,Nat.cast_sub (card_le_card hp.sub.1),hn,
    Nat.cast_sub (by omega : 12 ≤ Q.card)] at hh
  push_cast at hh
  have ht : (42:ℝ) < 2 * P.card + Q.card := by
    linarith only [hh,mul_lt_mul_of_pos_left hx hc]
  exact_mod_cast ht

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
