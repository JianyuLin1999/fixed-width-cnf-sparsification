import ThirtyThreeSpectrum

/-!
# Three extra marks on seven labels of price below seven halves
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven

theorem Family.quad_seven_model (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f Q) (he : Q.card = 7) (hz : left W w f T Q < 7/2) :
    Seven W w f T Q := by
  refine ⟨a,he,hz,?_,fun _ ht h => a.three_strict ho (hs.sub ht) h,hs⟩
  intro R hr
  exact a.four_below_three (by linarith only [a.price_drop hr,hz])

theorem Family.quad_seven_special (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f Q) (he : Q.card = 7) (hz : left W w f T Q < 7/2) :
    ∃ E ⊆ Q, E.card = 3 ∧ ∀ S, RowAt f Q S → S.card + (E ∩ S).card ≤ 5 := by
  obtain ⟨g,b⟩ := (a.quad_seven_model ho hs he hz).model ho
  let D : Finset (Fin 7) := {3,5,6}
  refine ⟨D.image g,by rw [←b.image];exact image_mono g (subset_univ _),
    by rw [card_image_of_injective _ b.inj];decide,?_⟩
  intro S hS
  by_cases hl : S.card ≤ 2
  · have ht : (D.image g ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  obtain ⟨i,rfl⟩ := b.cover _ hS (by omega)
  rw [←image_inter _ _ b.inj,card_image_of_injective _ b.inj,card_image_of_injective _ b.inj]
  exact (show ∀ i, (side i).card + (D ∩ side i).card ≤ 5 by decide) i

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
