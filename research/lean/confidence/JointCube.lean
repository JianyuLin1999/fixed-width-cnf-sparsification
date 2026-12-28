import JointTrace

/-!
# Packing partially specified binary words
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {U : Finset V} {P : Finset I} {Z O : I → Finset V} {b : I → ℕ} {m : ℕ}

variable (hz : ∀ i ∈ P, Z i ⊆ U) (ho : ∀ i ∈ P, O i ⊆ U)
    (hd : ∀ i ∈ P, Disjoint (Z i) (O i))
    (hs : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      (Z i ∩ O j).Nonempty ∨ (Z j ∩ O i).Nonempty)
include hz ho hd hs

/-- Each completion is represented by its set of ones. The admissible sets
form a Boolean interval, and incompatible prescriptions give disjoint intervals. -/
theorem joint_cube (hb : ∀ i ∈ P, b i + (Z i).card + (O i).card ≤ U.card) :
    (∑ i ∈ P, 2^(b i)) ≤ (2 : ℕ)^U.card := by
  let C := fun i => Icc (O i) (U \ Z i)
  have hp : (P : Set I).PairwiseDisjoint C := by
    intro i hi j hj hne
    refine disjoint_left.mpr fun X hx hy => ?_
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hx
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hy
    rcases hs i hi j hj hne with ⟨v,hv⟩|⟨v,hv⟩
    · obtain ⟨ha,hb⟩ := mem_inter.mp hv
      exact (mem_sdiff.mp (hi₂ (hj₁ hb))).2 ha
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact (mem_sdiff.mp (hj₂ (hi₁ hb))).2 ha
  have hu : P.biUnion C ⊆ U.powerset := by
    intro X hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_powerset.mpr fun _ h => (mem_sdiff.mp ((mem_Icc.mp hi).2 h)).1
  have he := card_le_card hu
  rw [card_biUnion hp,card_powerset] at he
  refine le_trans (sum_le_sum fun i hi => ?_) he
  unfold C
  rw [card_Icc_finset (subset_sdiff.mpr ⟨ho i hi,(hd i hi).symm⟩),
    card_sdiff_of_subset (hz i hi)]
  exact Nat.pow_le_pow_right (by decide) (by have := hb i hi; omega)

/-- The fraction of the cube covered by each word is its Kraft weight. -/
theorem joint_cube_kraft :
    (∑ i ∈ P, (1 : ℝ) / 2^((Z i).card + (O i).card)) ≤ 1 := by
  let n := fun i => (Z i).card + (O i).card
  have hn (i) (hi : i ∈ P) : n i ≤ U.card := by
    unfold n
    rw [← card_union_of_disjoint (hd i hi)]
    exact card_le_card (union_subset (hz i hi) (ho i hi))
  have he := joint_cube hz ho hd hs (b:=fun i => U.card - n i) (fun i hi => by
    rw [add_assoc,Nat.sub_add_cancel (hn i hi)])
  have hr : (∑ i ∈ P, (2 : ℝ)^(U.card - n i)) ≤ 2^U.card := by exact_mod_cast he
  refine le_trans (le_of_eq ?_) ((div_le_one (by positivity)).mpr hr)
  rw [sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,← pow_add,
    Nat.sub_add_cancel (hn i hi)]

/-- The budget may be smaller or larger than the number of coordinates. -/
theorem joint_cube_budget (hb : ∀ i ∈ P, b i + (Z i).card + (O i).card ≤ m) :
    (∑ i ∈ P, 2^(b i)) ≤ (2 : ℕ)^m := by
  have hr : (∑ i ∈ P, (2 : ℝ)^(b i)) ≤ 2^m := by
    apply (div_le_one (by positivity)).mp
    rw [sum_div]
    refine le_trans (sum_le_sum fun i hi => ?_) (joint_cube_kraft hz ho hd hs)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add,← add_assoc]
    exact pow_le_pow_right₀ (by norm_num) (hb i hi)
  exact_mod_cast hr

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
