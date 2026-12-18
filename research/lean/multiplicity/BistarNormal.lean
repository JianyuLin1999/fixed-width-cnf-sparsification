import BistarProduct

/-!
# A disjoint union of products, stable under adding a fresh star
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}

inductive Normal (W : Finset (Fin n)) (s : ℕ) : Finset (Assignment n) → Prop
  | empty : Normal W s ∅
  | atom {J : Finset (Finset (Fin n))} (A : Assignment n) (hj : Shape W s J) : Normal W s (box A J)
  | union {S T : Finset (Assignment n)} (hd : Disjoint S T) (hS : Normal W s S) (hT : Normal W s T) :
      Normal W s (S ∪ T)

theorem zero (W : Finset (Fin n)) (S : Finset (Assignment n)) : Normal W 0 S := by
  induction S using Finset.induction_on with
  | empty => exact .empty
  | @insert A V ha ih =>
    rw [← singleton_union]
    refine .union (by simpa using ha) ?_ ih
    rw [← singleton_box]
    exact .atom _ ⟨by simp,by simp,by simp,by simp⟩

theorem Normal.wider (h : Normal U s S) (hu : U ⊆ W) : Normal W s S := by
  induction h with
  | empty => exact .empty
  | atom A hj =>
    exact .atom _ ⟨hj.count,fun E he => (hj.inside _ he).trans hu,hj.tiny,hj.apart⟩
  | union hd _ _ ih it => exact .union hd ih it

def Fixed (S : Finset (Assignment n)) (D : Finset (Fin n)) :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ i ∈ D, A i = B i

theorem Fixed.smaller (hf : Fixed S D) (ht : T ⊆ S) : Fixed T D :=
  fun _ ha _ hb => hf _ (ht ha) _ (ht hb)

theorem lift_disjoint (hd : Disjoint S T) (hf : Fixed (S ∪ T) D) :
    Disjoint (liftStar S D) (liftStar T D) := by
  apply disjoint_left.mpr
  intro C hcs hct
  obtain ⟨A,ha,hac⟩ := mem_biUnion.mp hcs
  obtain ⟨B,hb,hbc⟩ := mem_biUnion.mp hct
  have he := base_unique hac hbc (hf _ (mem_union_left _ ha) _ (mem_union_right _ hb))
  exact disjoint_left.mp hd ha (he.symm ▸ hb)

theorem Normal.lift (ht : Normal U s S) (hs : U ⊆ W) (hd : Disjoint D U)
    (hD : D ⊆ W) (hm : Tiny D) (hf : Fixed S D) : Normal W (s+1) (liftStar S D) := by
  induction ht with
  | empty =>
    simp only [liftStar,biUnion_empty]
    exact .empty
  | atom A hj =>
    rw [lift_box A (hj.away hd)]
    exact .atom _ (hj.insert_group hs hd hD hm)
  | union h _ _ ih it =>
    rw [liftStar,union_biUnion]
    exact .union (lift_disjoint h hf) (ih (hf.smaller subset_union_left))
      (it (hf.smaller subset_union_right))

theorem by_bit (i : Fin n) (a : Bool) (h : Normal W s (sectionAt S i a))
    (h' : Normal W s (sectionAt S i (!a))) : Normal W s S := by
  have he : S = sectionAt S i a ∪ sectionAt S i (!a) := by
    ext A
    simp only [mem_union,mem_section]
    cases a <;> cases A i <;> simp
  rw [he]
  refine .union ?_ h h'
  apply disjoint_left.mpr
  intro A ha hb
  have he' := (mem_section.mp ha).2.symm.trans (mem_section.mp hb).2
  simp at he'

end
end Flagship.Binary.Stars
