import CrossTest
import GapTest

/-!
# A uniform two-sided family with a distinguished large link
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

namespace Board


abbrev Point (m i n j : ℕ) := (Fin m × Fin i) ⊕ (Fin n × Fin j)

def L (u : Fin m) : Finset (Point m i n j) :=
  univ.image fun x : Fin i => Sum.inl (u,x)

def R (v : Fin n) : Finset (Point m i n j) :=
  univ.image fun y : Fin j => Sum.inr (v,y)

theorem left_size (u : Fin m) :
    (L (i:=i) (n:=n) (j:=j) u).card = i := by
  rw [L,card_image_of_injective,card_univ,Fintype.card_fin]
  intro x y h
  simpa only [Sum.inl.injEq,Prod.mk.injEq,true_and] using h

theorem right_size (v : Fin n) :
    (R (m:=m) (i:=i) (j:=j) v).card = j := by
  rw [R,card_image_of_injective,card_univ,Fintype.card_fin]
  intro x y h
  simpa only [Sum.inr.injEq,Prod.mk.injEq,true_and] using h

theorem left_disj : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
    (L (i:=i) (n:=n) (j:=j)) := by
  intro u _ v _ hn
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨y,_,h⟩ := mem_image.mp hz'
  exact hn (congrArg Prod.fst (Sum.inl.inj h)).symm

theorem right_disj : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
    (R (m:=m) (i:=i) (j:=j)) := by
  intro u _ v _ hn
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨y,_,h⟩ := mem_image.mp hz'
  exact hn (congrArg Prod.fst (Sum.inr.inj h)).symm

theorem separate : Disjoint (univ.biUnion (L (m:=m) (i:=i) (n:=n) (j:=j)))
    (univ.biUnion R) := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨u,_,h⟩ := mem_biUnion.mp hz
  obtain ⟨v,_,h'⟩ := mem_biUnion.mp hz'
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  obtain ⟨y,_,hy⟩ := mem_image.mp h'
  contradiction

theorem full : univ.biUnion (L (m:=m) (i:=i) (n:=n) (j:=j)) ∪ univ.biUnion R = univ := by
  refine eq_univ_iff_forall.mpr ?_
  rintro (⟨u,x⟩|⟨v,y⟩)
  · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ u,mem_image.mpr ⟨_,mem_univ x,rfl⟩⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ v,mem_image.mpr ⟨_,mem_univ y,rfl⟩⟩)

def H (m i n j : ℕ) : Graph (Point m i n j) := cross univ L univ R

theorem span (u : Fin m) (v : Fin n) : (L (i:=i) (j:=j) u ∪ R v).card = i+j := by
  rw [card_union_of_disjoint,left_size,right_size]
  exact separate.mono (fun _ h => mem_biUnion.mpr ⟨_,mem_univ _,h⟩)
    (fun _ h => mem_biUnion.mpr ⟨_,mem_univ _,h⟩)

theorem uniform (E) (he : E ∈ H m i n j) : E.card = i+j := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp he
  exact span _ _

theorem valid (hi : 0 < i) : Local (H m i n j) (i+j) := by
  refine ⟨?_,fun E he => (uniform _ he).le,?_⟩
  · intro he
    have := uniform _ he
    simp only [card_empty] at this
    omega
  intro E he U hs D hd hu
  exact (card_le_card hu).not_gt ((uniform D hd).trans (uniform E he).symm ▸ card_lt_card hs)

end Board

end
end Flagship.Containers.Test
