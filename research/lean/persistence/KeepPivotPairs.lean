import KeepFine

/-!
# Summing the layer of size two in pivot order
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

theorem all_pairs (H : Graph V) (W Y : Finset V) (q : V → ℝ) (u : V) :
    (∑ P ∈ (available H W Y u).powersetCard 2,
      product q P * (if allows H Y u P then 1 else 0)) =
    ∑ P ∈ (blocked H W Y).powersetCard 2,
      product q P * (if allows H Y u P then 1 else 0) := by
  refine sum_subset ?_ ?_
  · intro P hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨hs.trans (filter_subset ..),hc⟩
  intro P hp hn
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  have h : ¬allows H Y u P := fun ha =>
    hn (mem_powersetCard.mpr ⟨in_available hs ha,hc⟩)
  simp [h]

theorem layer_by_pivot (H : Graph V) (W : Finset V) (z q w : V → ℝ) :
    layer H W z q w 2 = sumOn H W z w fun Y u =>
      ∑ P ∈ (available H W Y u).powersetCard 2,
        product q P * (if allows H Y u P then 1 else 0) := by
  rw [second]
  unfold sumOn volume
  simp only [all_pairs]
  refine sum_congr rfl fun Y _ => congrArg (product z Y * ·) (congrArg (okay H Y * ·) ?_)
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  simp only [pivots,charge,sum_filter,mul_sum,allows]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : Legal H ((Y ∪ P).erase u) <;> simp [h,mul_comm]

end
end Flagship.Containers.Routing.Persistence
