import ShallowMinimal

/-!
# The first two coefficients of the exact local polynomial
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem choose_odd (d : ℕ) : (2*d+1).choose 2 = (2*d+1)*d := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel,
    show (2*d+1)*(2*d) = 2*((2*d+1)*d) by ring]
  omega

theorem automatic (hr : ranked H W (2*d+1)) : LinearPairs H d := by
  intro E he C hs
  have ht : layer H C 2 ⊆ C.powersetCard 2 := by
    intro T h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨inside h,h'⟩
  refine (card_le_card ht).trans ?_
  rw [card_powersetCard,Nat.choose_two_right]
  have hm := (card_le_card hs).trans (hr _ he).2.2
  have hx := Nat.mul_le_mul_left C.card (show C.card-1 ≤ 2*d by omega)
  rw [show C.card*(2*d) = 2*(d*C.card) by ring] at hx
  omega

theorem two_layers (C : Finset V) (hx : 0 ≤ x) :
    C.card*x + (C.card.choose 2 : ℝ)*x^2 ≤ (1+x)^C.card-1 := by
  have h : Disjoint (C.powersetCard 1) (C.powersetCard 2) := by
    refine disjoint_left.mpr fun F hf hg => ?_
    have h₁ := (mem_powersetCard.mp hf).2
    have h₂ := (mem_powersetCard.mp hg).2
    omega
  have hs : C.powersetCard 1 ∪ C.powersetCard 2 ⊆ C.powerset.erase ∅ := by
    intro F hf
    rcases mem_union.mp hf with h | h <;>
      obtain ⟨hm,he⟩ := mem_powersetCard.mp h <;>
      exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (card_pos.mp (by omega)),mem_powerset.mpr hm⟩
  have he (k : ℕ) :
      (∑ F ∈ C.powersetCard k, x^F.card) = (C.card.choose k : ℝ)*x^k := by
    rw [sum_congr rfl (show ∀ F ∈ C.powersetCard k, x^F.card = x^k from
      fun _ h => by rw [(mem_powersetCard.mp h).2]),sum_const,nsmul_eq_mul,card_powersetCard]
  rw [←power_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  rw [sum_union h,he,he,Nat.choose_one_right,pow_one]

end
end Flagship.Containers.Routing.Traces
