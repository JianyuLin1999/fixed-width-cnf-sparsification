import PatternSplit

/-!
# One family of short patterns for every column in every row group

The key of a clause remembers the row group and the residual column.
A deterministic choice of a group containing the selected literal
suffices. Even overlapping row groups do not duplicate charges.
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X : Type} {p k : ℕ} {A F : CNF X}

structure Layout (A F : CNF X) (k : ℕ) where
  row : Clause X → Lit X
  cell : Clause X → Clause X × Clause X
  group : ∀ C ∈ F, (cell C).1 ∈ A
  within : ∀ C ∈ F, row C ∈ (cell C).1
  rest : ∀ C ∈ F, (cell C).2.card+1 ≤ k
  recover : ∀ C ∈ F, insert (row C) (cell C).2 = C

theorem layout_exists [Fintype X] [Nonempty X] {u : ℕ}
    (h : Chunks (univ : Finset (Lit X)) u A) (hw : Width F k) (hne : ∅ ∉ F) :
    Nonempty (Layout A F k) := by
  have he (C) (hc : C ∈ F) : ∃ l, l ∈ C :=
    nonempty_iff_ne_empty.mpr (fun he => hne (he ▸ hc))
  choose! r hr using he
  choose! g hg hmem using h.spans
  refine ⟨r,fun C => (g (r C),C.erase (r C)),?_,?_,?_,?_⟩
  · exact fun C _ => hg _ (mem_univ _)
  · exact fun C _ => hmem _ (mem_univ _)
  · intro C hc
    change (C.erase (r C)).card+1 ≤ k
    rw [card_erase_add_one (hr _ hc)]
    exact hw _ hc
  exact fun C hc => insert_erase (hr _ hc)

namespace Layout
variable (L : Layout A F k)

def cells := F.image L.cell

def fiber (a : Clause X × Clause X) := F.filter (fun C => L.cell C = a)

def rows (a : Clause X × Clause X) := (L.fiber a).image L.row

theorem shape {a : Clause X × Clause X} (ha : a ∈ L.cells) :
    a.1 ∈ A ∧ a.2.card+1 ≤ k := by
  obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
  exact ⟨L.group _ hc,L.rest _ hc⟩

theorem size [Fintype X] :
    L.cells.card ≤ A.card*B (Fintype.card X*2) (k-1) := by
  have hs : L.cells ⊆ A ×ˢ small (univ : Finset (Lit X)) (k-1) := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := L.shape ha
    exact mem_product.mpr ⟨h₁,mem_small.mpr ⟨subset_univ _,by omega⟩⟩
  apply (card_le_card hs).trans_eq
  rw [card_product,card_small]
  simp [Lit]

theorem rows_fit (a : Clause X × Clause X) : L.rows a ⊆ a.1 := by
  intro l hl
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hl
  obtain ⟨hc,he⟩ := mem_filter.mp hc
  rw [← he]
  exact L.within C hc

theorem rows_sum : ∑ a ∈ L.cells, (L.rows a).card ≤ F.card := by
  apply le_trans (sum_le_sum (fun a (_ : a ∈ L.cells) =>
    (show (L.rows a).card ≤ (L.fiber a).card from card_image_le)))
  exact (card_eq_sum_card_fiberwise (s:=F) (t:=L.cells) (f:=L.cell)
    (fun _ h => mem_image_of_mem _ h)).symm.le

theorem row_property (x : Assignment X) :
    Sat F x ↔ ∀ a ∈ L.cells, ∀ l ∈ L.rows a, x l.1 = l.2 ∨ holds x a.2 := by
  constructor
  · intro h a _ l hl
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hl
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    have hC := h C hc
    rwa [← L.recover _ hc,exists_mem_insert,he] at hC
  intro h C hc
  have hr : L.row C ∈ L.rows (L.cell C) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hc,rfl⟩)
  have hh := h (L.cell C) (mem_image_of_mem _ hc) _ hr
  rw [← L.recover _ hc,exists_mem_insert]
  exact hh

end Layout
end
end Flagship.Grouping
