import SpectrumShare

/-!
# The total overlap from inclusion and exclusion
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {f : Fin n → Finset V} {i j k l a b : Fin n}

theorem States.double_count (h : States H W w T f) (L : Finset (Fin n)) :
    2 * ∑ i ∈ L, mass w (free f i) = 2 * mass w (L.biUnion (free f)) +
      ∑ i ∈ L, ∑ j ∈ L, share w f i j := by
  induction L using Finset.induction_on with
  | empty => simp [mass]
  | @insert i L hi ih =>
    have hd : (↑L : Set (Fin n)).PairwiseDisjoint (piece f i) :=
      fun _ _ _ _ hjk => h.separate i hjk
    have he : free f i ∩ L.biUnion (free f) = L.biUnion (piece f i) := by
      rw [inter_biUnion]
      refine biUnion_congr rfl fun j hj => ?_
      exact (if_neg (show i ≠ j from fun eq => hi (eq ▸ hj))).symm
    have hu : (insert i L).biUnion (free f) = free f i ∪ L.biUnion (free f) := by
      ext v
      simp only [mem_biUnion,mem_insert,mem_union]
      aesop
    have hp : mass w (free f i ∪ L.biUnion (free f)) +
        (∑ j ∈ L, share w f i j) =
        mass w (free f i) + mass w (L.biUnion (free f)) := by
      unfold mass share mass
      rw [←sum_biUnion hd,←he,sum_union_inter]
    have hs : (∑ j ∈ L, share w f j i) = ∑ j ∈ L, share w f i j :=
      sum_congr rfl fun _ _ => share_symm _ _ _ _
    rw [hu,sum_insert hi,sum_insert hi,sum_insert hi,share_zero]
    simp_rw [sum_insert hi]
    rw [sum_add_distrib,hs]
    linarith

theorem States.volume (h : States H W w T f) :
    2*n*(mass w (active f) - T) ≤ 2 * mass w (active f) +
      ∑ i, ∑ j, share w f i j := by
  have hm := h.double_count univ
  simp_rw [h.free_size] at hm
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc] at hm
  rw [hm]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  have hu : univ.biUnion (free f) ⊆ active f :=
    biUnion_subset.mpr fun _ _ => sdiff_subset
  exact sum_le_sum_of_subset_of_nonneg hu fun v _ _ => (h.pos v).le

end
end Flagship.Containers.Routing.Precision.Spectrum
