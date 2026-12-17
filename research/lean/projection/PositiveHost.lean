import AverageSlice

/-!
# Positive instances on a prescribed set of variable names
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

open Typical

def Occurs (H : Graph n k) :=
  ∀ i : Fin n, ∃ e : Edge n k, i ∈ e.val ∧ e ∉ H

def graph (k : ℕ) (f : Fin n ≃ V) (P : Finset V → Prop) : Graph n k :=
  univ.filter fun e => P (e.val.image f)

variable {f : Fin n ≃ V} {P : Finset V → Prop}

theorem pull_back (f : Fin n ≃ V) (Z : Point n) :
    restrict f (Z.image f) = Z := by
  ext a
  simp [f.injective.eq_iff]

theorem push_on (f : Fin n ≃ V) (U : Finset V) : (restrict f U).image f = U := by
  ext v
  obtain ⟨i,rfl⟩ := f.surjective v
  simp [f.injective.eq_iff]

theorem graph_iff (h : Uniform k P) (f : Fin n ≃ V) (Z : Point n) :
    Z ∈ solutions (edges n k) (graph k f P) ↔ P (Z.image f) := by
  rw [clique_iff]
  constructor
  · intro hh
    apply (h _).mpr
    intro U hu he
    have h₁ : restrict f U ⊆ Z := by
      intro i hi
      have ht := hu (restrict_iff.mp hi)
      simpa [f.injective.eq_iff] using ht
    have h₂ : (restrict f U).card = k := by
      rw [← card_image_of_injective _ f.injective,push_on,he]
    have ht := (mem_filter.mp (hh ⟨_,mem_powersetCard.mpr ⟨subset_univ _,h₂⟩⟩ h₁)).2
    change P ((restrict f U).image f) at ht
    rwa [push_on] at ht
  intro hz e he
  exact mem_filter.mpr ⟨mem_univ _,h.mono (image_mono _ he) hz⟩

theorem graph_occurs (h : Appears k P) (f : Fin n ≃ V) : Occurs (graph k f P) := by
  intro i
  obtain ⟨U,hi,he,h'⟩ := h (f i)
  have hu : (restrict f U).card = k := by
    rw [← card_image_of_injective _ f.injective,push_on,he]
  refine ⟨⟨_,mem_powersetCard.mpr ⟨subset_univ _,hu⟩⟩,restrict_iff.mpr hi,?_⟩
  intro hh
  apply h'
  rw [← push_on f U]
  exact (mem_filter.mp hh).2

variable [Fintype V] [Fintype W]

def unused (W : Type) [Fintype W] (k : ℕ) :=
  (univ : Finset (Finset W)).filter fun Z => Z.card < k

theorem unused_nonempty (W : Type) [Fintype W] (hk : 0 < k) :
    (unused W k).Nonempty := ⟨∅,by simp [unused,hk]⟩

def filled (W : Type) [Fintype W] (k : ℕ) (P : Finset V → Prop) (Z : Finset (V ⊕ W)) :=
  P (restrict Sum.inl Z) ∧ (restrict Sum.inr Z).card < k

theorem fill_uniform (h : Uniform k P) : Uniform k (filled W k P) :=
  (h.restrict Sum.inl_injective).and ((uniform_size W k).restrict Sum.inr_injective)

theorem fill_appears (h : Appears k P) (hk : 0 < k) (hw : k ≤ Fintype.card W) :
    Appears k (filled W k P) := by
  rintro (v|w)
  · exact h.push Sum.inl_injective (Q:=filled W k P) (fun _ hh => hh.1) v
  have ht : Appears k (fun Z : Finset W => Z.card < k) := by
    intro a
    obtain ⟨U,hu,he⟩ := exists_superset_card_eq (by simpa : ({a} : Finset W).card ≤ k) hw
    exact ⟨U,hu (mem_singleton_self a),he,not_lt.mpr he.ge⟩
  exact ht.push Sum.inr_injective (Q:=filled W k P) (fun _ hh => hh.2) w

end
end Robust.Cube
