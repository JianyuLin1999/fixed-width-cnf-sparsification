import QuadDozenUnion

/-!
# More than half of any other disjoint row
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

theorem Family.dense_trace (a : Family W w f T)
    (hq : RowAt f J Q) (hx : extra W w f J Q < 3/2)
    (hp : RowAt f J P) (hd : Disjoint Q P) (hi : i ∈ J \ (Q ∪ P)) :
    ∃ U, RowAt f J U ∧ Disjoint Q U ∧ i ∈ U ∧ P.card < 2 * (P ∩ U).card := by
  by_contra! hh
  have h := a.trace_bound hq hp.sub.1 hd (mem_sdiff.mp hi).1
    (fun t => (mem_sdiff.mp hi).2 (mem_union_left _ t)) (b:=P.card / (2:ℝ)) (by
      intro U hu hu' t
      have he : 2 * ((P ∩ U).card:ℝ) ≤ P.card := by exact_mod_cast hh U hu hu' t
      linarith only [he])
  have he : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp.ne
  linarith only [h,mul_lt_mul_of_pos_right hx he]

theorem Failure.other_label (a : Failure W w f T J 5) (hn : J.card = 33)
    (hq : RowAt f J Q) (hp : RowAt f J P) : ∃ i, i ∈ J \ (Q ∪ P) := by
  have h₁ : 2 * P.card < J.card := by exact_mod_cast a.row_half hp
  have h₂ : 2 * Q.card < J.card := by exact_mod_cast a.row_half hq
  obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ J ⊆ Q ∪ P from by
    intro ht
    have := (card_le_card ht).trans (card_union_le Q P)
    omega)
  exact ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩

theorem Failure.donor_low (a : Failure W w f T J 5) (hn : J.card = 33)
    (hz : left W w f T J < 6)
    (hq : RowAt f J Q) (he : Q.card = 16)
    (hp : RowAt f J P) (hd : Disjoint Q P) : left W w f T P < 9/2 := by
  have hx : 3/2 ≤ extra W w f J P := by
    by_contra! h
    obtain ⟨i,hi⟩ := a.other_label hn hp hq
    obtain ⟨U,hu,_,hiu,ht⟩ := a.fam.dense_trace hp h hq hd.symm hi
    have := QuadDozen.eighthalf a hn hq hu
      (fun e => (mem_sdiff.mp hi).2 (mem_union_right _ (e.symm ▸ hiu)))
    omega
  linarith only [hz,left_drop (T:=T) hp hx]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
