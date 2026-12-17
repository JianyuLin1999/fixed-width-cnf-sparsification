import EssentialCores
import HostRestriction
import FiberRecall

/-!
# Preservation of positive premises when some bits are fixed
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


variable {B Y : Type} [Fintype V] [Fintype Y]
    {S W : Finset (Finset X)} {p : ℕ}

def cheap (W : Finset (Finset X)) (p : ℝ) :=
  ∃ S, Controlled S W ∧ (S.card:ℝ) ≤ p

theorem Controlled.freeze [DecidableEq (Finset X)] (h : Controlled S W) (e : Finset V × B ≃ Finset X) (b : B)
    (L : Finset X → Finset V)
    (h₁ : ∀ U Z, U ⊆ e (Z,b) → L U ⊆ Z)
    (h₂ : ∀ U Z Z', U ⊆ e (Z,b) → L U ⊆ Z' → U ⊆ e (Z',b)) :
    Controlled (S.image L) (fiber e b W) := by
  intro Z hz
  rw [fiber_iff]
  apply h
  intro U hu he
  obtain ⟨T,ht,h₃,h₄⟩ := hz (L U) (mem_image_of_mem _ hu) (h₁ U Z he)
  have hm := h₁ _ T (Subset.rfl : e (T,b) ⊆ _)
  exact ⟨e (T,b),fiber_iff.mp ht,h₂ _ Z T he h₃,h₂ _ T Z Subset.rfl (hm.trans h₄)⟩

theorem split_subset (U : Finset (V ⊕ Y)) (Z : Finset V) (b : Finset Y) :
    U ⊆ (split V Y).symm (Z,b) ↔
      Cube.restrict Sum.inl U ⊆ Z ∧ Cube.restrict Sum.inr U ⊆ b := by
  simp [split,subset_iff,Sum.forall]

theorem freeze_right {S W : Finset (Finset (V ⊕ Y))} (h : Controlled S W) (b : Finset Y) :
    Controlled (S.image (Cube.restrict Sum.inl)) (fiber (split V Y).symm b W) := by
  refine h.freeze (split V Y).symm b (Cube.restrict Sum.inl) ?_ ?_
  · exact fun U Z hu => ((split_subset U Z b).mp hu).1
  exact fun U Z Z' hu hi => (split_subset U Z' b).mpr ⟨hi,((split_subset U Z b).mp hu).2⟩

variable {n : ℕ}
theorem rename_subset (f : Fin n ≃ (V ⊕ Y)) (b : Finset Y) (U : Finset (Fin n)) (Z : Finset V) :
    U ⊆ assign f (Equiv.refl _) (Z,b) ↔
    Cube.restrict Sum.inl (U.image f) ⊆ Z ∧ Cube.restrict Sum.inr (U.image f) ⊆ b := by
  rw [← split_subset]
  have he := assign_zero f (Equiv.refl _) Z b
  have hi : (assign f (Equiv.refl _) (Z,b)).image f = (split V Y).symm (Z,b) :=
    (split V Y).eq_symm_apply.mpr he
  rw [← hi]
  simp [subset_iff,f.injective.eq_iff]

theorem cheap.rename {W : Finset (Finset (Fin n))} {p : ℝ} (h : cheap W p)
    (f : Fin n ≃ (V ⊕ Y)) (b : Finset Y) :
    cheap (fiber (assign f (Equiv.refl _)) b W) p := by
  obtain ⟨S,hs,hp⟩ := h
  let L := fun U : Finset (Fin n) => Cube.restrict Sum.inl (U.image f)
  refine ⟨S.image L,hs.freeze (assign f (Equiv.refl _)) b L ?_ ?_,(Nat.cast_le.mpr card_image_le).trans hp⟩
  · exact fun U Z hu => ((rename_subset f b U Z).mp hu).1
  exact fun U Z Z' hu hi => (rename_subset f b U Z').mpr ⟨hi,((rename_subset f b U Z).mp hu).2⟩

end
end Robust.Explicit
