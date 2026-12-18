import BistarSlots

/-!
# The exact neighbourhood test at one saved clause, including arbitrary multiplicity
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {F : Fin m → CNF n} {ι : Type}
variable {f : Arrows S L} {Z : Set S}

theorem of_centres (h : Centres f Z) : Feasible 1 L S := by
  obtain ⟨k,F,hf,he⟩ := reindex (fun r : f.Label Z => Arrows.piece r) Arrows.atomic
  refine exact_iff.mpr ⟨k,F,⟨?_,fun A => (he A).trans_le (Arrows.budget h _)⟩,hf⟩
  ext A
  rw [←positive_load,he]
  have hj : (∑ r : f.Label Z, Hit (Arrows.piece r) A) =
      (univ.filter fun r : f.Label Z => A ∈ sol (Arrows.piece r)).card := by simp [Hit]
  rw [hj,card_pos]
  constructor
  · rintro ⟨r,hr⟩
    exact Arrows.safe (mem_filter.mp hr).2
  intro ha
  obtain ⟨r,hr⟩ := Arrows.complete h ⟨A,ha⟩
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,hr⟩⟩

theorem criterion : Feasible 1 L S ↔ Expands S L := by
  refine ⟨expands_of_feasible,fun h => ?_⟩
  obtain ⟨f⟩ := arrows h
  obtain ⟨Z,hZ⟩ := centres f
  exact of_centres hZ

theorem test_all :
    (∃ m, ∃ F : Fin m → CNF n,
      covered F = ↑S ∧ (∀ A, Multiplicity.load F A ≤ L) ∧
      (∀ i, width 2 (F i)) ∧ ∀ i, (F i).card < n) ↔
      ∀ T ⊆ S, T.card ≤ 2*L*(neigh S T).card := by
  rw [←show Feasible 1 L S ↔ ∀ T ⊆ S, T.card ≤ 2*L*(neigh S T).card from criterion]
  simp only [Feasible,Represents,and_assoc,Nat.lt_iff_add_one_le]

end
end Flagship.Binary.Stars
