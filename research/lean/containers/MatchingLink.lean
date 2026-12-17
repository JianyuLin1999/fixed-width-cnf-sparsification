import MatchingBoard

/-!
# Balancing the two matchings and charging one link
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

namespace Board


theorem accepted (hi : 0 < i)
    (hp : 0 < p) (hp' : p < 1/2) (ha : 0 ≤ a) (ha' : a ≤ 1-p)
    (hb : a^i+a^j ≤ 1) (h : a^i * (1-p^i)^m = a^j * (1-p^j)^n) :
    Good (H m i n j) (i+j) p a := by
  have he : Local (H m i n j) (i+j) := valid hi
  refine ⟨he,hp,hp',ha,by linarith,?_⟩
  refine cross_test hp hp' ha ha' left_disj right_disj separate full he.no_empty
    (fun u _ => left_size u) (fun v _ => right_size v) hb ?_
  rw [side_empty _ p (fun u _ => left_size u),side_empty _ p (fun v _ => right_size v),
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  exact h

theorem distinct (u : Fin m) (hj : 0 < j) :
    Function.Injective (fun v : Fin n => L (i:=i) (j:=j) u ∪ R v) := by
  intro v v' hv
  have hh : (Sum.inr (v,⟨0,hj⟩) : Point m i n j) ∈ L u ∪ R v :=
    mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  dsimp only at hv
  rw [hv] at hh
  rcases mem_union.mp hh with h|h
  · obtain ⟨_,_,h⟩ := mem_image.mp h
    contradiction
  obtain ⟨_,_,h⟩ := mem_image.mp h
  exact (congrArg Prod.fst (Sum.inr.inj h)).symm

theorem big (u : Fin m) (hj : 0 < j) (hp : 0 ≤ p) :
    n*p^j ≤ load (H m i n j) p (L u) j := by
  have h : univ.image (fun v : Fin n => L u ∪ R v) ⊆ link (H m i n j) (L u) j := by
    intro E he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    exact mem_link.mpr ⟨mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩,
      subset_union_left,by rw [span,left_size]⟩
  have h' := card_le_card h
  rw [card_image_of_injective _ (distinct u hj),card_univ,Fintype.card_fin] at h'
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h') (by positivity)

end Board

end
end Flagship.Containers.Test
