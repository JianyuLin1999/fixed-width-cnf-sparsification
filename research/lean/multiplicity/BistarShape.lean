import ParityPartition

/-!
# A product of edges and two-leaf stars on disjoint coordinates
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}

def toggle (A : Assignment n) (i : Fin n) : Assignment n := update A i (!(A i))

@[simp] theorem toggle_here (A : Assignment n) (i : Fin n) : toggle A i i = !(A i) :=
  update_self ..

theorem toggle_else (ne : j ≠ i) : toggle A i j = A j := update_of_ne ne _ _

@[simp] theorem toggle_toggle (A : Assignment n) (i : Fin n) : toggle (toggle A i) i = A := by
  simp [toggle,update_idem,update_eq_self]

theorem toggle_ne (A : Assignment n) (i : Fin n) : toggle A i ≠ A := by
  intro h
  have he := congrFun h i
  simp at he

theorem toggle_inj (A : Assignment n) : Injective (toggle A) := by
  intro i j he
  by_contra hn
  have hh := congrFun he i
  simp [toggle_else hn] at hh

def Near (A B : Assignment n) := ∃ i, toggle A i = B

theorem Near.symm (h : Near A B) : Near B A := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,toggle_toggle _ _⟩

def star (A : Assignment n) (D : Finset (Fin n)) : Finset (Assignment n) :=
  insert A (D.image (toggle A))

theorem in_star : B ∈ star A D ↔ B = A ∨ ∃ i ∈ D, toggle A i = B := by
  simp [star]

theorem star_size (A : Assignment n) (D : Finset (Fin n)) : (star A D).card = D.card + 1 := by
  have hn : A ∉ D.image (toggle A) := by simp [toggle_ne]
  rw [star,card_insert_of_notMem hn,card_image_of_injective _ (toggle_inj _)]

def Tiny (D : Finset (Fin n)) := D.Nonempty ∧ D.card ≤ 2

structure Shape (W : Finset (Fin n)) (s : ℕ) (J : Finset (Finset (Fin n))) : Prop where
  count : J.card = s
  inside : ∀ D ∈ J, D ⊆ W
  tiny : ∀ D ∈ J, Tiny D
  apart : (↑J : Set (Finset (Fin n))).PairwiseDisjoint id

def support (J : Finset (Finset (Fin n))) := J.biUnion id

def Guide (A : Assignment n) (J : Finset (Finset (Fin n))) (B : Assignment n) :=
  (∀ i, i ∉ support J → B i = A i) ∧
    ∀ D ∈ J, ∀ i ∈ D, ∀ j ∈ D, B i ≠ A i → B j ≠ A j → i = j

def box (A : Assignment n) (J : Finset (Finset (Fin n))) : Finset (Assignment n) :=
  univ.filter (Guide A J)

@[simp] theorem in_box : B ∈ box A J ↔ Guide A J B := by simp [box]

theorem centre (A : Assignment n) (J : Finset (Finset (Fin n))) : A ∈ box A J :=
  in_box.mpr ⟨fun _ _ => rfl, fun _ _ _ _ _ _ h => (h rfl).elim⟩

theorem Shape.outside (h : Shape W s J) (hi : i ∉ W) : i ∉ support J := by
  intro he
  obtain ⟨D,hD,hx⟩ := mem_biUnion.mp he
  exact hi (h.inside D hD hx)

theorem Shape.size (h : Shape W s J) : (support J).card = ∑ D ∈ J, D.card :=
  card_biUnion h.apart

end
end Flagship.Binary.Stars
