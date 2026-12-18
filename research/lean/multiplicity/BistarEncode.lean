import BistarShape

/-!
# Each product of s stars needs at most n minus s clauses
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}

def pairFormula (A : Assignment n) (D : Finset (Fin n)) : CNF n :=
  if D.card = 2 then {D.image fun i => (i,A i)} else ∅

def formula (A : Assignment n) (J : Finset (Finset (Fin n))) : CNF n :=
  ((univ \ support J).image fun i => {(i,A i)}) ∪ J.biUnion (pairFormula A)

theorem pair_test (ht : Tiny D) : B ∈ sol (pairFormula A D) ↔
    ∀ i ∈ D, ∀ j ∈ D, B i ≠ A i → B j ≠ A j → i = j := by
  by_cases he : D.card = 2
  · obtain ⟨i,j,hne,hD⟩ := card_eq_two.mp he
    rw [pairFormula,if_pos he,hD]
    simp [sol]
    grind
  have hle : D.card ≤ 1 := by have := ht.2; omega
  rw [pairFormula,if_neg he]
  exact ⟨fun _ i hi j hj _ _ => card_le_one.mp hle _ hi _ hj,by simp [sol]⟩

theorem formula_test (h : Shape W s J) (A : Assignment n) :
    models (formula A J) = box A J := by
  ext B
  rw [model,in_box]
  constructor
  · intro hb
    refine ⟨fun i hi => ?_,fun D hd => (pair_test (h.tiny D hd)).mp ?_⟩
    · obtain ⟨l,hl,hb⟩ := hb {(i,A i)} (mem_union_left _
        (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,rfl⟩))
      rw [mem_singleton] at hl
      subst l
      exact hb
    intro c hc
    exact hb _ (mem_union_right _ (mem_biUnion.mpr ⟨D,hd,hc⟩))
  rintro ⟨hb,hp⟩ c hc
  rcases mem_union.mp hc with h₁|h₂
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
    exact ⟨_,mem_singleton_self _,hb i (mem_sdiff.mp hi).2⟩
  obtain ⟨D,hd,hc⟩ := mem_biUnion.mp h₂
  exact (pair_test (h.tiny D hd)).mpr (hp D hd) c hc

theorem formula_width (A : Assignment n) (J : Finset (Finset (Fin n))) : width 2 (formula A J) := by
  intro c hc
  rcases mem_union.mp hc with h₁|h₂
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
    simp
  obtain ⟨D,hd,hc⟩ := mem_biUnion.mp h₂
  rw [pairFormula] at hc
  split at hc
  · rename_i he
    rw [mem_singleton] at hc
    subst c
    exact card_image_le.trans_eq he
  simp at hc

theorem formula_budget (h : Shape W s J) (A : Assignment n) : (formula A J).card + s ≤ n := by
  have hs : ∀ D ∈ J, (pairFormula A D).card + 1 ≤ D.card := by
    intro D hd
    rw [pairFormula]
    split
    · rename_i he
      simp [he]
    simpa using card_pos.mpr (h.tiny D hd).1
  have h₁ := sum_le_sum hs
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,h.count,←h.size] at h₁
  have h₂ : ((univ \ support J).image fun i => ({(i,A i)} : Clause n)).card ≤
      (univ \ support J).card := card_image_le
  have h₃ := card_sdiff_add_card_eq_card (subset_univ (support J))
  rw [card_univ,Fintype.card_fin] at h₃
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  have h₄ := card_biUnion_le (s:=J) (t:=pairFormula A)
  omega

end
end Flagship.Binary.Stars
