import GuardOptimal

/-!
# Trading one copied edge for one additional clause
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


def plus (z : Clause V → V) (b : Bool) (C : Clause V) := insert (z C,b) C

theorem split_copies {B' : CNF V} (hu : ∀ C ∈ B', C.card = k) (hn : k < Fintype.card V) (G : CNF V) :
    ∃ F, models F = models G ∧ Disjoint F B' ∧ F.card ≤ G.card + (G ∩ B').card := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
  have h : ∀ C ∈ B', ∃ x : V, x ∉ C.image Prod.fst := by
    intro C hc
    by_contra! he
    have hs : univ ⊆ C.image Prod.fst := fun v _ => he v
    have hh := (card_le_card hs).trans card_image_le
    rw [card_univ,hu C hc] at hh
    exact hn.not_ge hh
  choose! z hz using h
  let T := G ∩ B'
  let R := G \ B'
  let D := fun b => T.image (plus z b)
  have hd (b : Bool) : Disjoint (D b) B' := by
    apply disjoint_left.mpr
    intro Q hQ hh
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hQ
    have hc := (mem_inter.mp hC).2
    have he : (z C,b) ∉ C := fun hv => hz C hc (mem_image_of_mem Prod.fst hv)
    have hs := hu _ hh
    rw [plus,card_insert_of_notMem he,hu C hc] at hs
    omega
  have hr : R.card+T.card = G.card := card_sdiff_add_card_inter _ _
  have h₀ (b : Bool) : (D b).card ≤ T.card := card_image_le
  refine ⟨R ∪ (D false ∪ D true),?_,disjoint_union_left.mpr
    ⟨sdiff_disjoint,disjoint_union_left.mpr ⟨hd _,hd _⟩⟩,?_⟩
  · ext Z
    rw [mem_models,mem_models]
    constructor
    · intro hs C hC
      by_cases hc : C ∈ B'
      · have ht : C ∈ T := mem_inter.mpr ⟨hC,hc⟩
        have ha (b : Bool) (hb : bits Z (z C) ≠ b) (hm : (plus z b C) ∈ D false ∪ D true) :
            ∃ m ∈ C, bits Z m.1 = m.2 := by
          obtain ⟨m,hm',he⟩ := hs _ (mem_union_right _ hm)
          exact ⟨m,(mem_insert.mp hm').resolve_left (fun h' => hb (by rw [h'] at he; exact he)),he⟩
        cases hh : bits Z (z C)
        · exact ha true (by simp [hh]) (mem_union_right _ (mem_image_of_mem _ ht))
        exact ha false (by simp [hh]) (mem_union_left _ (mem_image_of_mem _ ht))
      exact hs _ (mem_union_left _ (mem_sdiff.mpr ⟨hC,hc⟩))
    intro hs C hC
    have hh (b : Bool) (he : C ∈ D b) : ∃ m ∈ C, bits Z m.1 = m.2 := by
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp he
      obtain ⟨m,hm,hz'⟩ := hs _ (mem_inter.mp hQ).1
      exact ⟨m,mem_insert_of_mem hm,hz'⟩
    rcases mem_union.mp hC with hC' | hC'
    · exact hs C (mem_sdiff.mp hC').1
    exact (mem_union.mp hC').elim (hh _) (hh _)
  · refine (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (h₀ _) (h₀ _))) _ |>.trans ?_)
    rw [←Nat.add_assoc,hr]

end
end Robust.Guards
