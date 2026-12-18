import BistarExtend

/-!
# Inserting a new direction in a product and separating its fibres
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}

theorem no_change (hb : B ∈ box A (insert D J)) (hh : ∀ i ∈ D, B i = A i) :
    B ∈ box A J := by
  obtain ⟨hb,hp⟩ := in_box.mp hb
  apply in_box.mpr
  refine ⟨?_,fun E he => hp _ (mem_insert_of_mem he)⟩
  intro i hi
  by_cases hd : i ∈ D
  · exact hh _ hd
  exact hb _ (by simp [support,hd,show i ∉ J.biUnion id from hi])

theorem lift_box (A : Assignment n) (h : Disjoint D (support J)) :
    liftStar (box A J) D = box A (insert D J) := by
  ext B
  rw [liftStar,mem_biUnion]
  constructor
  · rintro ⟨C,hc,hh⟩
    rcases in_star.mp hh with he|⟨i,hi,rfl⟩
    · subst C
      obtain ⟨hb,hp⟩ := in_box.mp hc
      apply in_box.mpr
      constructor
      · intro i hi
        rw [support,biUnion_insert,id_eq,mem_union,not_or] at hi
        exact hb i hi.2
      intro E he
      rcases mem_insert.mp he with rfl|he
      · exact fun _ hi _ _ hn => (hn (hb _ (disjoint_left.mp h hi))).elim
      exact hp _ he
    exact toggle_mem h hc hi
  intro hb
  by_cases he : ∀ i ∈ D, B i = A i
  · exact ⟨_,no_change hb he,in_star.mpr (Or.inl rfl)⟩
  push Not at he
  obtain ⟨i,hi,hne⟩ := he
  exact ⟨_,restore h hb hi hne,in_star.mpr (Or.inr ⟨i,hi,toggle_toggle _ _⟩)⟩

theorem singleton_box (A : Assignment n) : box A ∅ = {A} := by
  ext B
  simp [Guide,support,funext_iff]

theorem single_star (A : Assignment n) (D : Finset (Fin n)) : box A {D} = star A D := by
  have h := lift_box (J:=∅) (D:=D) A (by simp [support])
  simpa [liftStar,singleton_box] using h.symm

theorem star_outside (h : C ∈ star A D) (hi : i ∉ D) : C i = A i := by
  rcases in_star.mp h with rfl|⟨j,hj,rfl⟩
  · rfl
  exact toggle_else (ne_of_mem_of_not_mem hj hi).symm

theorem base_unique (ha : C ∈ star A D) (hb : C ∈ star B D) (he : ∀ i ∈ D, A i = B i) :
    A = B := by
  funext i
  by_cases hi : i ∈ D
  · exact he _ hi
  exact (star_outside ha hi).symm.trans (star_outside hb hi)

end
end Flagship.Binary.Stars
