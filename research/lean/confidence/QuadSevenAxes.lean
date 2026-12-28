import QuadSevenCorner

/-!
# At most four exterior labels can mark two four-sides each
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven SevenModel SevenStage

namespace SevenLocal
variable {g : Fin 7 → I} {i j : Fin 6} {k l : I} {v₀ : V} {p : Fin 7}

theorem two (s : SevenLocal H W w f T P Q g) (hk : k ∈ P \ Q)
    (ht : ∀ x ∈ Q, ∃ R, RowAt f Q R ∧ x ∈ R ∧ through W f Q R k) :
    2 ≤ (axes.filter fun i => through W f Q ((side i).image g) k).card := by
  obtain ⟨i,hi,hi'⟩ := s.central hk ht (by decide : 0 ∈ centre)
  have h₀ : ∀ i, 0 ∈ side i → i ∈ axes := by decide
  have h₁ : ∀ i ∈ axes, ∃ p ∈ centre, ∀ j, p ∈ side j →
      j = Seven.opposite i ∨ j ∈ axes ∧ i ≠ j := by decide
  obtain ⟨p,hp,hp'⟩ := h₁ i (h₀ i hi)
  obtain ⟨j,hj,hj'⟩ := s.central hk ht hp
  rcases hp' j hj with h|⟨h,h'⟩
  · subst j
    exact (s.no_opposites hk hi' hj').elim
  have hs : ({i,j} : Finset (Fin 6)) ⊆
      axes.filter (fun i => through W f Q ((side i).image g) k) :=
    insert_subset (mem_filter.mpr ⟨h₀ i hi,hi'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h,hj'⟩))
  have hh := card_le_card hs
  rw [card_pair h'] at hh
  exact hh

theorem three (s : SevenLocal H W w f T P Q g) (hu : ∀ R, RowAt f P R → R.card ≤ 7)
    (hi : i ∈ axes) :
    ((P \ Q).filter fun k => through W f Q ((side i).image g) k).card ≤ 3 := by
  let L := (P \ Q).filter fun k => through W f Q ((side i).image g) k
  change L.card ≤ 3
  rcases L.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h];simp
  obtain ⟨hk,v,hv,hv',hvk⟩ := mem_filter.mp hk
  have hr := (mem_filter.mp (living_sub s.row.sub.1 hv)).2
  have hh : ¬ omissions f P v ⊆ Q := fun h => (mem_sdiff.mp hk).2
    (h (mem_omissions.mpr ⟨(mem_sdiff.mp hk).1,hvk⟩))
  have hs : L ⊆ omissions f P v \ Q := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_sdiff.mpr ⟨mem_omissions.mpr ⟨(mem_sdiff.mp hj).1,
      fun h => hh (s.internal hj hj' (mem_filter.mpr ⟨hv,hv'⟩) h)⟩,(mem_sdiff.mp hj).2⟩
  refine (card_le_card hs).trans ?_
  rw [card_sdiff,←omissions_inside s.row.sub.1,hv',card_image_of_injective _ s.model.inj,
    axes_card i hi]
  have := hu _ hr
  omega

theorem four (s : SevenLocal H W w f T P Q g) (hu : ∀ R, RowAt f P R → R.card ≤ 7)
    (ht : ∀ l ∈ P \ Q, ∀ p ∈ Q, ∃ R, RowAt f Q R ∧ p ∈ R ∧ through W f Q R l) :
    (P \ Q).card ≤ 4 := by
  have hh : (P \ Q).card * 2 ≤ axes.card * 3 := by
    calc
      _ = ∑ _k ∈ P \ Q, 2 := by simp
      _ ≤ ∑ k ∈ P \ Q, (axes.filter fun i => through W f Q ((side i).image g) k).card :=
        sum_le_sum fun k hk => s.two hk (ht k hk)
      _ = ∑ i ∈ axes, ((P \ Q).filter fun k => through W f Q ((side i).image g) k).card := by
        simp only [Finset.card_filter]
        rw [sum_comm]
      _ ≤ ∑ _i ∈ axes, 3 := sum_le_sum fun _ hi => s.three hu hi
      _ = _ := by simp
  rw [show axes.card = 3 by decide] at hh
  omega

end SevenLocal

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
