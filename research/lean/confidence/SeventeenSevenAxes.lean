import SeventeenSevenCentral

/-!
# Two four-sides through each outside label
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven SevenModel
namespace SevenStage
variable {g : Fin 7 → I} {k : I} {p j l : Fin 7}

def axes : Finset (Fin 6) := {0,1,2}

theorem axes_card : ∀ i ∈ axes, (side i).card = 4 := by decide

theorem two_axes (s : SevenStage H W w f T J Q g)
    (hP : RowAt f J P) (hd : Disjoint Q P) (he : 5 ≤ P.card)
    (hk : k ∈ J \ (Q ∪ P)) :
    ∃ i ∈ axes, ∃ j ∈ axes, i ≠ j ∧
      through W f Q ((side i).image g) k ∧ through W f Q ((side j).image g) k := by
  obtain ⟨i,hi,hi'⟩ := s.central hP hd he hk (by decide : 0 ∈ centre)
  have h₀ : ∀ i, 0 ∈ side i → i ∈ axes := by decide
  have h₁ : ∀ i ∈ axes, ∃ p ∈ centre, ∀ j, p ∈ side j →
      j = Seven.opposite i ∨ j ∈ axes ∧ i ≠ j := by decide
  obtain ⟨p,hp,hp'⟩ := h₁ i (h₀ i hi)
  obtain ⟨j,hj,hj'⟩ := s.central hP hd he hk hp
  rcases hp' j hj with h|⟨h,h'⟩
  · subst j
    exact (s.no_opposites (mem_sdiff.mpr
      ⟨(mem_sdiff.mp hk).1,fun h => (mem_sdiff.mp hk).2 (mem_union_left _ h)⟩) hi' hj').elim
  exact ⟨i,h₀ i hi,j,h,h',hi',hj'⟩

theorem opposite_row (s : SevenStage H W w f T J Q g) :
    13/7 ≤ extra W w f J Q ∧ ∃ P, RowAt f J P ∧ Disjoint Q P ∧ P.card = 7 ∧
      ∀ R, RowAt f J R → Disjoint Q R → 5 ≤ R.card → R = P := by
  let F := fun i => (side i).image g
  have hi : Injective F := fun _ _ => s.model.unique_side
  refine s.fail.seven_opposite s.pure s.count s.price s.maxRow s.row s.seven.size
    (axes.image F) (by rw [card_image_of_injective _ hi];decide) ?_ ?_
  · intro A ha
    obtain ⟨i,h,rfl⟩ := mem_image.mp ha
    exact ⟨(s.model.rows i).sub.1,by
      unfold F;rw [card_image_of_injective _ s.model.inj,axes_card i h]⟩
  intro P hp hd he k hk
  obtain ⟨i,h,j,h',hn,hi',hj'⟩ := s.two_axes hp hd he hk
  have hs : ({F i,F j} : Finset (Finset I)) ⊆
      (axes.image F).filter (fun A => through W f Q A k) :=
    insert_subset (mem_filter.mpr ⟨mem_image_of_mem F h,hi'⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_image_of_mem F h',hj'⟩))
  have hh := card_le_card hs
  rw [card_pair (hi.ne hn)] at hh
  exact hh

theorem price_bound (s : SevenStage H W w f T J Q g) :
    left W w f T Q < 22/7 := by
  linarith only [s.price,left_drop (T:=T) s.row s.opposite_row.1]

end SevenStage

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
