import Containers

/-!
# Minimal edges and a decreasing measure for both answers to a query

No finiteness assumption on the vertex type is needed. The yes branch can
identify different edges, and the no branch can insert an edge already present.
Both possibilities can only decrease the sum of edge sizes.
-/

namespace Flagship.Containers
open Finset

variable {V : Type*} {B : Graph V} {E U : Finset V} {r : ℕ}

/-- Total number of incidences, used for well-founded recursion. -/
def edgeMass (B : Graph V) : ℕ := ∑ E ∈ B, E.card

variable [DecidableEq V]

/-- Keep precisely the inclusion-minimal edges. -/
def trim (B : Graph V) : Graph V :=
  B.filter fun E => ∀ F ∈ B, F ⊆ E → F = E

theorem trim_subset (B : Graph V) : trim B ⊆ B :=
  Finset.filter_subset _ _

theorem trim_cover (B : Graph V) : ∀ E ∈ B, ∃ F ∈ trim B, F ⊆ E := by
  intro E he
  let C := B.filter fun F => F ⊆ E
  have hC : C.Nonempty := ⟨E, Finset.mem_filter.mpr ⟨he, Finset.Subset.refl E⟩⟩
  obtain ⟨F,hF,hmin⟩ := Finset.exists_min_image C Finset.card hC
  obtain ⟨hf,hfe⟩ := Finset.mem_filter.mp hF
  refine ⟨F, Finset.mem_filter.mpr ⟨hf, ?_⟩, hfe⟩
  intro G hg hgf
  exact Finset.eq_of_subset_of_card_le hgf
    (hmin G (Finset.mem_filter.mpr ⟨hg, hgf.trans hfe⟩))

theorem trim_antichain (B : Graph V) :
    ∀ E ∈ trim B, ∀ F ∈ trim B, F ⊆ E → F = E :=
  fun _ he F hf => (Finset.mem_filter.mp he).2 F (trim_subset B hf)

theorem trim_size (hw : ∀ E ∈ B, E.Nonempty ∧ E.card ≤ r) :
    ∀ F ∈ trim B, F.Nonempty ∧ F.card ≤ r :=
  fun F hf => hw F (trim_subset B hf)

/-- The queried edge loses at least one vertex. All other edges only shrink. -/
theorem trim_yes_lt (he : E ∈ B) (hu : U.Nonempty) (hs : U ⊂ E) :
    edgeMass (trim (B.image fun F => F \ U)) < edgeMass B := by
  obtain ⟨v,hv⟩ := hu
  have hproper : E \ U ⊂ E := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro h
    exact (Finset.mem_sdiff.mp (h (hs.1 hv))).2 hv
  unfold edgeMass
  calc
    _ ≤ ∑ F ∈ B.image (fun F => F \ U), F.card :=
      Finset.sum_le_sum_of_subset (trim_subset _)
    _ ≤ ∑ F ∈ B, (F \ U).card :=
      Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ < ∑ F ∈ B, F.card :=
      Finset.sum_lt_sum (fun _ _ => Finset.card_le_card Finset.sdiff_subset)
        ⟨E,he,Finset.card_lt_card hproper⟩

/-- Inserting the proper face makes the queried edge redundant. -/
theorem trim_no_lt (he : E ∈ B) (hs : U ⊂ E) :
    edgeMass (trim (insert U B)) < edgeMass B := by
  have hsub : trim (insert U B) ⊆ insert U (B.erase E) := by
    intro F hf
    obtain ⟨hf',hmin⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_insert.mp hf' with rfl | h
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_,h⟩)
      intro heq
      subst F
      exact (Finset.ssubset_iff_subset_ne.mp hs).2 (hmin U (Finset.mem_insert_self _ _) hs.1)
  unfold edgeMass
  calc
    _ ≤ ∑ F ∈ insert U (B.erase E), F.card := Finset.sum_le_sum_of_subset hsub
    _ ≤ U.card + ∑ F ∈ B.erase E, F.card := by
      by_cases h : U ∈ B.erase E
      · rw [Finset.insert_eq_of_mem h]
        exact Nat.le_add_left _ _
      · rw [Finset.sum_insert h]
    _ < E.card + ∑ F ∈ B.erase E, F.card := Nat.add_lt_add_right (Finset.card_lt_card hs) _
    _ = ∑ F ∈ B, F.card := Finset.add_sum_erase B Finset.card he

/-- The antichain hypothesis rules out edges swallowed by the queried face. -/
theorem trim_yes_size (ha : ∀ E ∈ B, ∀ F ∈ B, F ⊆ E → F = E)
    (he : E ∈ B) (hs : U ⊂ E) (hw : ∀ E ∈ B, E.Nonempty ∧ E.card ≤ r) :
    ∀ F ∈ trim (B.image fun F => F \ U), F.Nonempty ∧ F.card ≤ r := by
  apply trim_size
  intro F hf
  obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hf
  refine ⟨Finset.sdiff_nonempty.mpr ?_, (Finset.card_le_card Finset.sdiff_subset).trans (hw G hg).2⟩
  intro hgu
  exact hs.2 ((ha E he G hg (hgu.trans hs.1)) ▸ hgu)

theorem trim_no_size (he : E ∈ B) (hu : U.Nonempty) (hs : U ⊂ E)
    (hw : ∀ E ∈ B, E.Nonempty ∧ E.card ≤ r) :
    ∀ F ∈ trim (insert U B), F.Nonempty ∧ F.card ≤ r := by
  apply trim_size
  intro F hf
  rcases Finset.mem_insert.mp hf with rfl | h
  · exact ⟨hu, (Finset.card_le_card hs.1).trans (hw E he).2⟩
  · exact hw F h

end Flagship.Containers
