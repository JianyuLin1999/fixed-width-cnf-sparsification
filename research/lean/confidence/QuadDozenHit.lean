import QuadDozenBill
import QuadSevenModel

/-!
# A donor through a prescribed point covers a seven- or eight-trace
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B N R S : Finset I} {i j k : I}

namespace QuadDozen

theorem hit (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hq : RowAt f J Q) (hx : extra W w f J Q < 3/2)
    (hs : S ⊆ J \ Q) (he : 7 ≤ S.card) (hu : S.card ≤ 8)
    (hz : left W w f T S < 7/2) (hd : Separated w f S) (hi : i ∈ J \ Q) :
    ∃ R, RowAt f J R ∧ Disjoint Q R ∧ i ∈ R ∧ S ⊆ R := by
  obtain ⟨E,hE,b,hb,ht⟩ :
      ∃ E ⊆ S, ∃ b : ℕ, S.card + E.card = 2*b ∧
        ∀ A, RowAt f S A → A.card + (E ∩ A).card ≤ b := by
    by_cases h : S.card = 7
    · obtain ⟨E,hE,eE,h'⟩ := a.quad_seven_special ho hd h hz
      exact ⟨E,hE,5,by omega,h'⟩
    refine ⟨∅,empty_subset _,4,by rw [card_empty];omega,fun A hA => ?_⟩
    rw [empty_inter,card_empty,add_zero]
    exact a.four_below_three (by linarith only [a.price_drop hA,hz])
  by_contra! h
  have hh := bill a hq hs (hE.trans hs) hi (b:=2*b) (c:=b) (by
    intro R hR hdR
    split
    next hm =>
      have hn := h R hR hdR hm
      have hl : (S ∩ R).card < S.card :=
        card_lt_card ⟨inter_subset_left, fun t => hn (t.trans inter_subset_right)⟩
      have h₁ : E ∩ (S ∩ R) = E ∩ R := by rw [←inter_assoc,inter_eq_left.mpr hE]
      by_cases hp : 0 < (S ∩ R).card
      · have hh := ht _ (hR.tri_trace (hs.trans sdiff_subset) hp hl)
        rw [h₁] at hh
        omega
      have := card_le_card (inter_subset_inter hE (Subset.rfl : R ⊆ R))
      omega
    next =>
      have := card_le_card (show S ∩ R ⊆ S from inter_subset_left)
      have := card_le_card (show E ∩ R ⊆ E from inter_subset_left)
      omega)
  have hb' : (S.card:ℝ) + E.card = 2*b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  push_cast at hh
  linarith only [hh,hb',mul_lt_mul_of_pos_left hx hp]

end QuadDozen

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
