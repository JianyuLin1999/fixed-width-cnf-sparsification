import SpectralPolynomial
import ExplicitGeometry
import Mathlib.Algebra.Polynomial.BigOperators

namespace ExplicitSpectrum
open Finset Polynomial
open scoped BigOperators Classical
variable {p k : ℕ} [Fact p.Prime]
private theorem rootPoly_eq (I : Finset (ZMod p)) (hk : I.card < k) :
    ExplicitCNF.poly (rootDirection p k I) = RootProduct.rootProd I := by
  have nd : (RootProduct.rootProd I).natDegree = I.card := by
    simp [RootProduct.rootProd]
  let q : degreeLT (ZMod p) k := ⟨RootProduct.rootProd I, mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (nd ▸ hk)))⟩
  exact congrArg Subtype.val ((degreeLTEquiv (ZMod p) k).symm_apply_apply q)

theorem root_shift_eval (I : Finset (ZMod p)) (hk : I.card < k)
    (f : Coeff p k) (c : ZMod p) (hc : c ∈ I) :
    (ExplicitCNF.poly (f+rootDirection p k I)).eval c = (ExplicitCNF.poly f).eval c := by
  have add (u v : Coeff p k) : ExplicitCNF.poly (u+v) = ExplicitCNF.poly u + ExplicitCNF.poly v := by
    simp [ExplicitCNF.poly]
  simp only [add, rootPoly_eq I hk, eval_add, RootProduct.rootProd, eval_prod]
  have z : (∏ i ∈ I, eval c (X - C i)) = (0 : ZMod p) := by
    apply prod_eq_zero hc
    simp
  rw [z, add_zero]

theorem cols_missed_count {X : Type*} [Fintype X] [DecidableEq X] (x : X ↪ ZMod p)
    (r : ℕ) (hs : 0 < Fintype.card X)
    (D : Finset X → Finset (Coeff p (r+2)))
    (depends : ∀ I ∈ (univ : Finset X).powersetCard (r+1), ∀ f g : Coeff p (r+2),
      (∀ c ∈ I, (ExplicitCNF.poly f).eval (x c) = (ExplicitCNF.poly g).eval (x c)) →
      (f ∈ D I ↔ g ∈ D I))
    (U : Finset (Coeff p (r+2)))
    (miss : ∀ f ∈ U, ∀ I ∈ (univ : Finset X).powersetCard (r+1), f ∉ D I) :
    (U.card : ℝ) * (∑ I ∈ (univ : Finset X).powersetCard (r+1), ((D I).card : ℝ)) ≤
      ((((Fintype.card X).choose (r+1) : ℕ) : ℝ)*(r+1)/(Fintype.card X)) *
        (Fintype.card (Coeff p (r+2)) : ℝ)^2 := by
  classical
  let S := (univ : Finset X).map x
  have hS : S.card = Fintype.card X := by simp [S]
  let J := (univ : Finset X).powersetCard (r+1)
  let a (I : Finset X) := rootDirection p (r+2) (I.map x)
  apply missed_count J a _ (by positivity) _ D _ U miss
  · intro χ hχ
    let Z := J.filter fun I => χ (a I) = 1
    let W := (S.powersetCard (r+1)).filter fun I => χ (rootDirection p (r+2) I) = 1
    have sub : Z.image (Finset.map x) ⊆ W := by
      intro e he
      obtain ⟨I,hi,rfl⟩ := mem_image.mp he
      obtain ⟨hI,hc⟩ := mem_filter.mp hi
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr (subset_univ _), ?_⟩, hc⟩
      rw [card_map, (mem_powersetCard.mp hI).2]
    have num : Z.card ≤ W.card := by
      have mm := card_le_card sub
      rwa [card_image_of_injective _ (Finset.map_injective x)] at mm
    have ev := root_annihilation r S (by omega) χ hχ
    change (S.card : ℝ) * (W.card : ℝ) ≤ _ at ev
    rw [hS] at ev
    apply (le_div_iff₀ (by exact_mod_cast hs)).mpr
    calc
      _ ≤ (W.card : ℝ) * (Fintype.card X : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)
      _ ≤ _ := by rwa [mul_comm]
  · intro I hI f
    apply depends I hI
    intro c hc
    exact root_shift_eval (I.map x) (by rw [card_map,(mem_powersetCard.mp hI).2]; omega)
      f (x c) (mem_map.mpr ⟨c,hc,rfl⟩)

#print axioms cols_missed_count
end ExplicitSpectrum
