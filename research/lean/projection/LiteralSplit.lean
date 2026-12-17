import AdaptiveWorstCase

/-!
# Shortening arbitrary-width clauses using literal sets, with no syntactic assumptions
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


abbrev Record (V : Type) := CNF V × Finset (Lit V)

def missed (Q : Finset (Lit V)) (y : Assignment V) := ∀ l ∈ Q, y l.1 ≠ l.2
def meets (R : Record V) (y : Assignment V) := Sat R.1 y ∧ missed R.2 y

def tall (w : ℕ) (F : CNF V) := F.filter fun C => w < C.card
def within (F : CNF V) (A : Finset (Lit V)) := ∀ C ∈ F, C ⊆ A
def keep (F : CNF V) (C U : Clause V) := insert U (F.erase C)
def trimAll (F : CNF V) (U : Clause V) := F.image (· \ U)

variable {F : CNF V} {C U Q A : Clause V}

theorem split_sat (hu : U ⊆ C) (Q : Clause V) (y : Assignment V) :
    meets (F,Q) y ↔ meets (keep F C U,Q) y ∨ meets (trimAll F U,Q ∪ U) y := by
  constructor
  · rintro ⟨h,hq⟩
    by_cases hh : missed U y
    · right
      constructor
      · intro S hs
        obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
        obtain ⟨l,hl,he⟩ := h T ht
        exact ⟨l,mem_sdiff.mpr ⟨hl,fun hi => hh l hi he⟩,he⟩
      exact fun l hl => (mem_union.mp hl).elim (hq l) (hh l)
    left
    refine ⟨?_,hq⟩
    intro T ht
    obtain h₁|h₂ := mem_insert.mp ht
    · subst T
      unfold missed at hh
      push Not at hh
      exact hh
    exact h T (mem_erase.mp h₂).2
  rintro (⟨h,hq⟩ | ⟨h,hq⟩)
  · refine ⟨?_,hq⟩
    intro T ht
    by_cases he : T = C
    · subst T
      obtain ⟨l,hl,hy⟩ := h U (mem_insert_self _ _)
      exact ⟨l,hu hl,hy⟩
    exact h _ (mem_insert_of_mem (mem_erase.mpr ⟨he,ht⟩))
  refine ⟨?_,fun l hl => hq l (mem_union_left _ hl)⟩
  intro T ht
  obtain ⟨l,hl,hy⟩ := h _ (mem_image_of_mem (fun T => T \ U) ht)
  exact ⟨l,(mem_sdiff.mp hl).1,hy⟩

theorem keep_card (hc : C ∈ F) (U : Clause V) : (keep F C U).card ≤ F.card := by
  exact (card_insert_le _ _).trans_eq (card_erase_add_one hc)

theorem keep_tall (hc : C ∈ tall w F) (hu : U.card = w) :
    (tall w (keep F C U)).card < (tall w F).card := by
  have he : tall w (keep F C U) ⊆ (tall w F).erase C := by
    intro T ht
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    have hh := mem_erase.mp ((mem_insert.mp ht).resolve_left (by rintro rfl; omega))
    exact mem_erase.mpr ⟨hh.1,mem_filter.mpr ⟨hh.2,ht'⟩⟩
  exact (card_le_card he).trans_lt (card_erase_lt_of_mem hc)

theorem trim_tall (F : CNF V) (U : Clause V) (w : ℕ) :
    (tall w (trimAll F U)).card ≤ (tall w F).card := by
  have he : tall w (trimAll F U) ⊆ trimAll (tall w F) U := by
    intro T ht
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨hT,ht'.trans_le (card_le_card sdiff_subset)⟩,rfl⟩
  exact (card_le_card he).trans card_image_le

theorem keep_in (h : within F A) (hc : C ∈ F) (hu : U ⊆ C) :
    within (keep F C U) A := by
  intro T ht
  rcases mem_insert.mp ht with rfl|he
  · exact hu.trans (h _ hc)
  exact h _ (mem_erase.mp he).2

theorem trim_in (h : within F A) (U : Clause V) : within (trimAll F U) (A \ U) := by
  intro T ht
  obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
  intro l hl
  exact mem_sdiff.mpr ⟨h T hT (mem_sdiff.mp hl).1,(mem_sdiff.mp hl).2⟩

end
end Robust.Wide
