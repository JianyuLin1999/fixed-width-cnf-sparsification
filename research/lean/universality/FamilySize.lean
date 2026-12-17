import Spanning

/-!
# The number of target graphs is at most exponential in n log n
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

theorem edge_bound {H : Host n} (hh : H ⊆ pairs n) (hd : Deg H Δ) :
    H.card ≤ n*Δ := by
  let L := fun v : Fin n => H.filter (fun E => v ∈ E)
  have hs : H ⊆ univ.biUnion L := by
    intro E he
    have hk := (mem_powersetCard.mp (hh he)).2
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < E.card by omega)
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨he,hv⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ v : Fin n, (L v).card := card_biUnion_le
    _ ≤ ∑ _ : Fin n, Δ := sum_le_sum fun v _ => hd v
    _ = _ := by simp

theorem pair_count (n : ℕ) : (pairs n).card ≤ n^2 := by
  rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]
  exact Nat.choose_le_pow _ _

theorem family_count (hn : (pairs n).card ≤ 2^j) (hj : 0 < j)
    (P : Host n → Prop) (Δ : ℕ) :
    (family n Δ P).card ≤ 2^((2*j)*(n*Δ)) := by
  let L := fun i => powersetCard i (pairs n)
  have hs : family n Δ P ⊆ (range (n*Δ+1)).biUnion L := by
    intro H hh
    obtain ⟨h,hΔ,_⟩ := mem_filter.mp hh
    have hu := mem_powerset.mp h
    exact mem_biUnion.mpr ⟨H.card,mem_range.mpr (Nat.lt_succ_of_le (edge_bound hu hΔ)),
      mem_powersetCard.mpr ⟨hu,rfl⟩⟩
  have hx : n*Δ+1 ≤ 2^(j*(n*Δ)) := by
    refine (Nat.lt_two_pow_self (n := n*Δ)).trans_le ?_
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hj)
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ i ∈ range (n*Δ+1), (L i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range (n*Δ+1), 2^(j*(n*Δ)) := by
      refine sum_le_sum fun i hi => ?_
      rw [show (L i).card = _ from card_powersetCard i (pairs n)]
      refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hn _).trans ?_)
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,card_range,show 2*j*(n*Δ) = j*(n*Δ)+j*(n*Δ) by ring,pow_add]
      exact Nat.mul_le_mul_right _ hx

end
end Flagship.Containers.Routing.Universality
