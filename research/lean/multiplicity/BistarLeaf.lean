import BistarCut

/-!
# The two classes with a leaf are disjoint unions of edges and two-leaf stars
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {p : Bool}
local notation "Slice" => Parity.Region
local notation "Core" => Parity.Minimal

def petal (i j : Fin n) (p : Bool) : Finset (Fin n) := if p then {i,j} else {i}

theorem petal_sub (i j : Fin n) (p : Bool) : petal i j p ⊆ {i,j} := by
  cases p <;> simp [petal]

theorem petal_tiny (i j : Fin n) (p : Bool) : Tiny (petal i j p) := by
  cases p
  · simp [Tiny,petal]
  exact ⟨insert_nonempty ..,card_le_two⟩

def wing (S : Finset (Assignment n)) (i j : Fin n) (a d p : Bool) :=
  liftStar (base S i j a d p) (petal i j p)

theorem wing_disjoint (S : Finset (Assignment n)) (i j : Fin n) (a d : Bool) :
    Disjoint (wing S i j a d false) (wing S i j a d true) := by
  apply disjoint_left.mpr
  intro C hC hC'
  obtain ⟨A,ha,ht⟩ := mem_biUnion.mp hC
  obtain ⟨B,hb,ht'⟩ := mem_biUnion.mp hC'
  have hu : C ∈ star A {i,j} := by
    rcases in_star.mp ht with he|⟨r,hr,he⟩
    · exact in_star.mpr (Or.inl he)
    exact in_star.mpr (Or.inr ⟨r,petal_sub _ _ _ hr,he⟩)
  obtain ⟨_,h₁,h₂,h₅⟩ := in_base.mp ha
  obtain ⟨_,h₃,h₄,h₆⟩ := in_base.mp hb
  have he : A = B := by
    refine base_unique hu ht' ?_
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> simp_all
  rw [he,h₆] at h₅
  contradiction

theorem wing_sub (hl : Leaf G i j a d) (h : Slice S G W) (hi : i ∈ W) (p : Bool) :
    wing S i j a d p ⊆ S := by
  intro B hb
  obtain ⟨A,ha,he⟩ := mem_biUnion.mp hb
  obtain ⟨ha,_,hd,hp⟩ := in_base.mp ha
  rcases in_star.mp he with rfl|⟨r,hr,rfl⟩
  · exact ha
  by_cases he : r = i
  · subst r
    exact (mem_section.mp (hl.give h hi (mem_section.mpr ⟨ha,hd⟩) _)).1
  have hx : p = true ∧ r = j := by
    cases p <;> simp [petal] at hr <;> grind
  rw [hx.2]
  exact of_decide_eq_true (hp.trans hx.1)

theorem backward (h : A i ≠ a) : toggle (update A i a) i = A := by
  simp [toggle,update_idem,← Bool.eq_not_of_ne h,update_eq_self]

theorem wings (hl : Leaf G i j a d) (h : Slice S G W) (hi : i ∈ W)
    (hj : j ∈ W) (hp : Pure G j d) :
    S = wing S i j a d false ∪ wing S i j a d true := by
  apply Subset.antisymm _ (union_subset (wing_sub hl h hi _) (wing_sub hl h hi _))
  intro B hb
  by_cases hd : B j = d
  · let A := update B i a
    have ha : A ∈ sectionAt S j d := hl.give h hi (mem_section.mpr ⟨hb,hd⟩) a
    let p := decide (toggle A j ∈ S)
    have hm : B ∈ wing S i j a d p := by
      refine mem_biUnion.mpr ⟨A,in_base.mpr ⟨(mem_section.mp ha).1,
        update_self ..,(mem_section.mp ha).2,rfl⟩,in_star.mpr ?_⟩
      by_cases he : B i = a
      · exact Or.inl (by simp [A,← he,update_eq_self])
      exact Or.inr ⟨i,by cases p <;> simp [petal],backward he⟩
    cases hh : p
    · exact mem_union_left _ (hh ▸ hm)
    exact mem_union_right _ (hh ▸ hm)
  apply mem_union_right
  have hg := h.raise hj hp hb
  have ht := backward hd
  refine mem_biUnion.mpr ⟨_,in_base.mpr ⟨(mem_section.mp hg).1,
    (update_of_ne hl.1 _ _).trans (hl.forces (h.legal _ hb) (Bool.eq_not_of_ne hd)),
    update_self ..,decide_eq_true (ht.symm ▸ hb)⟩,in_star.mpr ?_⟩
  exact Or.inr ⟨j,by simp [petal],ht⟩

end
end Flagship.Binary.Stars
