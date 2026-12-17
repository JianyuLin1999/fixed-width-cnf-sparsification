import WordLaw

/-!
# A short set must miss many cells
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

theorem uncovered (A : Finset (ι → J)) :
    Fintype.card (ι × J) ≤ A.card * Fintype.card ι + (holes A).card := by
  let B := (A ×ˢ (univ : Finset ι)).image fun z => (z.2,z.1 z.2)
  have hb : B.card ≤ A.card * Fintype.card ι :=
    card_image_le.trans_eq (by rw [card_product,card_univ])
  have hs : univ ⊆ B ∪ holes A := by
    intro e _
    by_cases he : e ∈ holes A
    · exact mem_union_right _ he
    have h := (mem_holes _ _).not.mp he
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
    exact mem_union_left _ (mem_image.mpr ⟨(x,e.1),mem_product.mpr ⟨hy,mem_univ _⟩,
      Prod.ext rfl (mem_cell.mp hx)⟩)
  exact card_univ.symm.le.trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right hb _)))

theorem short (A : Finset (ι → J)) (h : A.card < Fintype.card J) :
    Fintype.card (ι × J) ≤ 2^A.card * (holes A).card := by
  have hu := uncovered A
  rw [Fintype.card_prod] at hu ⊢
  have hi : Fintype.card ι ≤ (holes A).card := by
    have := Nat.mul_le_mul_left (Fintype.card ι) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ,mul_comm _ A.card] at this
    omega
  refine hu.trans ?_
  have hz := Nat.mul_le_mul_right (holes A).card
    (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=A.card)))
  rw [Nat.succ_mul] at hz
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _) hz

theorem short_ratio (hc : 0 ≤ c) (hs : c ≤ 1/8) (A : Finset (ι → J))
    (ha : A.Nonempty) (h : A.card < Fintype.card J) :
    4*c^A.card*Fintype.card (ι × J) ≤ (holes A).card := by
  have h₁ : (Fintype.card (ι × J):ℝ) ≤ 2^A.card * (holes A).card := by
    exact_mod_cast short A h
  have h₂ : (c*2)^A.card ≤ 1/4 := by
    have hh := pow_le_pow_of_le_one (show 0 ≤ c*2 by linarith) (by linarith)
      (show 1 ≤ A.card from card_pos.mpr ha)
    rw [pow_one] at hh
    linarith
  rw [mul_pow] at h₂
  refine (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*c^A.card by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (holes A).card)]

end
end Flagship.Containers.Routing.Sprinkle.Words
