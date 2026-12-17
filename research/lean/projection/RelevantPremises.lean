import Resistance

/-!
# Ignoring every short premise whose positive support is legal
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


variable [Fintype I] [DecidableEq I]

def relevant (k : ℕ) (Z S : Finset (Finset V)) :=
  S.filter fun U => k < U.card ∨ U ∉ Z

theorem wire_forbidden {x : Sample I k d g w l} {i : I × Fin w} (hi : i ∈ slots x) :
    wire x i ∈ forbidden k (layer I (solutions k d g w l)) := by
  obtain ⟨i,j⟩ := i
  have hj := slots_mem.mp hi
  rw [wire]
  dsimp only
  cases he : x i with
  | inl m => exact core_clause (i,(m.2.1 j,m.2.2 j))
  | inr _ => simp [he,live] at hj

theorem free_short {Z S : Finset (Finset V)} {T B : Finset V} {A : Finset X} {f : X → Finset V}
    (hp : (↑A : Set X).PairwiseDisjoint f)
    (hf : ∀ i ∈ A, (f i).card = k ∧ f i ∉ Z)
    (hw : Works (footprint B (relevant k Z S)) T A f (k+1) r) :
    Works (footprint B S) T A f (k+1) r := by
  obtain ⟨G,hg,hr,hc⟩ := hw
  refine ⟨G,hg,hr,?_⟩
  intro U hu ht
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hu
  by_cases h : k < W.card ∨ W ∉ Z
  · exact hc _ (mem_image_of_mem _ (mem_filter.mpr ⟨hw,h⟩)) ht
  push Not at h
  have h₁ : (W ∩ B).card ≤ k := (card_le_card inter_subset_left).trans h.1
  refine ⟨(touch_card G f _ (fun _ hi _ hj => hp (hg hi) (hg hj))).trans (h₁.trans (by omega)),?_⟩
  intro i hi h₂
  have hh := hf i (hg hi)
  have he := eq_of_subset_of_card_le (h₂.trans inter_subset_left) (h.1.trans hh.1.ge)
  exact hh.2 (he.symm ▸ h.2)

end
end Robust.Explicit
