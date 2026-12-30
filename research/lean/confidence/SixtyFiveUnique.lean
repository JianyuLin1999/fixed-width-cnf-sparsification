import SixtyFiveSlack

/-!
# Uniqueness of a row extending a large intersection
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

/-- A maximal disjoint row Q and a second row X have a large common
trace. A cheap pool forces X to contain every exterior label. -/
theorem Family.common_extension (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hX : RowAt f J X)
    (hd : Disjoint P Q) (hd' : Disjoint P X) (hx : ¬X ⊆ Q)
    (ha : RowAt f Q A) (he : A = Q ∩ X) (hn : 9 ≤ A.card)
    (hm : ∀ Y, RowAt f J Y → Disjoint P Y → Y.card ≤ Q.card)
    (hb : HalfSample f A) (hu : extra W w f J P < 3/2) :
    J.card + A.card ≤ P.card + 2*Q.card := by
  have hsub : J ⊆ P ∪ (Q ∪ X) := by
    intro i hi
    by_cases hiP : i ∈ P
    · exact mem_union_left _ hiP
    refine mem_union_right _ ?_
    by_cases hiQ : i ∈ Q
    · exact mem_union_left _ hiQ
    obtain ⟨Y,hY,hdY,hiY,hAY⟩ := hb.extend a hp hu (ha.sub.1.trans hq.sub.1)
      (hd.mono_right ha.sub.1) (mem_sdiff.mpr ⟨hi,hiP⟩)
    have hqY : ¬Q ⊆ Y := fun h => hiQ (eq_of_subset_of_card_le h (hm Y hY hdY) ▸
      (show i ∈ Y from hiY))
    have hqX : ¬Q ⊆ X := fun h => hx (le_of_eq
      (eq_of_subset_of_card_le h (hm X hX hd')).symm)
    have hAX : A ⊆ X := he.symm ▸ inter_subset_right
    rcases a.no_second_side hw hr hc ho hz hq hX hY hqX hx hqY hn ha.sub.1 hAX hAY with h|h
    · exact False.elim (hiQ (h hiY))
    exact mem_union_right _ (h ▸ hiY)
  have h₀ := (card_le_card hsub).trans (card_union_le _ _)
  have h₁ := card_union_add_card_inter Q X
  have h₂ := hm X hX hd'
  rw [he]
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
