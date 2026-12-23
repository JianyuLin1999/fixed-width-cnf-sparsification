import KeepOptimal

/-!
# Splitting a set equally among its pairs
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def completion (q : V → ℝ) (B : Finset V) :=
  ∑ T ∈ B.powerset, product q T / ((T.card + 2).choose 2 : ℝ)

omit [DecidableEq V] in
theorem completion_mono (hq : ∀ v, 0 ≤ q v) (hs : S ⊆ T) :
    completion q S ≤ completion q T :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs)
    (fun U _ _ => div_nonneg (Rounding.product_nn hq U) (by positivity))

theorem extend_pair (hs : P ⊆ U) (hc : P.card = 2) (q : V → ℝ) (a : ℝ) :
    product q P * a * completion q (U \ P) =
    ∑ R ∈ U.powerset, if P ⊆ R then product q R * (a / (R.card.choose 2 : ℝ)) else 0 := by
  rw [completion,mul_sum,←sum_filter]
  apply sum_bij' (fun T _ => T ∪ P) (fun R _ => R \ P)
  · intro T ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      ((mem_powerset.mp ht).trans sdiff_subset) hs),subset_union_right⟩
  · intro R hr
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hr).1)
      (Subset.refl _))
  · intro T ht
    exact union_sdiff_cancel_right (disjoint_left.mpr fun _ hv hw =>
      (mem_sdiff.mp (mem_powerset.mp ht hv)).2 hw)
  · intro R hr
    exact sdiff_union_of_subset (mem_filter.mp hr).2
  intro T ht
  have hd : Disjoint T P := disjoint_left.mpr fun _ hv hw =>
    (mem_sdiff.mp (mem_powerset.mp ht hv)).2 hw
  rw [card_union_of_disjoint hd,hc,product,product,product,prod_union hd]
  ring

theorem split_pairs (U : Finset V) (q : V → ℝ) (b : Finset V → ℝ) :
    (∑ P ∈ U.powersetCard 2, product q P * b P * completion q (U \ P)) =
    ∑ R ∈ U.powerset, product q R * ((∑ P ∈ R.powersetCard 2, b P) /
      (R.card.choose 2 : ℝ)) := by
  refine Eq.trans (sum_congr rfl fun P hp => extend_pair (mem_powersetCard.mp hp).1
    (mem_powersetCard.mp hp).2 q (b P)) ?_
  rw [sum_comm]
  refine sum_congr rfl fun R hr => ?_
  have he : (U.powersetCard 2).filter (fun P => P ⊆ R) = R.powersetCard 2 := by
    ext P
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (mem_powerset.mp hr),h.2⟩,h.1⟩⟩
  rw [←sum_filter,he,←mul_sum,←sum_div]

end
end Flagship.Containers.Routing.Persistence
