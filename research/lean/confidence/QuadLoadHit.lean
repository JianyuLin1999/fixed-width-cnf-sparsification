import QuadDistribution
import QuadPairForce

/-!
# A row meeting both sides hits a witness distribution
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B N R S K : Finset I} {i j k : I}

variable {b c L : ℝ}

namespace Witness

theorem miss_bound (d : Witness f J P Q K b) (R : Finset I) :
    d.avoid R ≤ 1 := by
  rw [←d.total]
  refine sum_le_sum fun v hv => ?_
  split
  · exact le_rfl
  · exact d.pos v hv

theorem miss_self (d : Witness f J P Q K b) : d.avoid P = 0 := by
  apply sum_eq_zero
  intro v hv
  have hn : ¬ Disjoint (omissions f J v) P := by
    obtain ⟨i,hi⟩ := d.hits v hv
    exact not_disjoint_iff.mpr ⟨i,(mem_inter.mp hi).2,(mem_inter.mp hi).1⟩
  exact if_neg hn

theorem miss_point (d : Witness f J P Q K b) (hi : i ∈ P) (hi' : i ∈ R) :
    d.avoid R + b ≤ 1 := by
  refine (add_le_add (le_refl _) (d.covers i hi)).trans ?_
  rw [avoid,←sum_add_distrib,←d.total]
  refine sum_le_sum fun v hv => ?_
  by_cases h : i ∈ omissions f J v
  · have hn := not_disjoint_iff.mpr (show ∃ j ∈ omissions f J v, j ∈ R from ⟨i,h,hi'⟩)
    simp [h,hn]
  rw [if_neg h,add_zero]
  split
  · exact le_rfl
  · exact d.pos v hv

/-- Summing the label probabilities counts each hit at most four times
when the row meets both sides of the partition. -/
theorem miss_average (d : Witness f J P Q K b) (a : Failure W w f T J 5)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hk : K = J \ (P ∪ Q)) (hl : K.Nonempty) (hr : RowAt f J R)
    (ht : Disjoint K R) (hq' : ¬ Disjoint Q R) :
    4 * d.avoid R + (P ∩ R).card * b ≤ 4 := by
  obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp hq'
  obtain ⟨k,hk'⟩ := hl
  have hcap (v) (hv : v ∈ d.support) : ((P ∩ R) ∩ omissions f J v).card ≤ 4 := by
    have hX := d.row v hv
    obtain ⟨i,hi,hiq,hix⟩ := a.outside_two hq hX
    have hip : i ∈ P := by
      by_contra hn
      exact hix (d.through v hv (by rw [hk];simp [hi,hn,hiq]))
    have hh := a.pair_cyclic hp hX hr (fun h => hix (h hip))
      (fun h => disjoint_left.mp ht hk' (h (d.through v hv hk')))
      (fun h => disjoint_left.mp hd (h hj') hj)
    rwa [inter_right_comm] at hh
  have hsum : ((P ∩ R).card:ℝ) * b ≤
      ∑ v ∈ d.support, ∑ i ∈ P ∩ R, if i ∈ omissions f J v then d.prob v else 0 := by
    rw [sum_comm,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i hi => d.covers i (mem_inter.mp hi).1
  refine (add_le_add (le_refl _) hsum).trans ?_
  rw [avoid,mul_sum,←sum_add_distrib]
  conv_rhs => rw [show (4:ℝ) = 4 * (∑ v ∈ d.support, d.prob v) by rw [d.total,mul_one],mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,show (P ∩ R).filter (fun i => i ∈ omissions f J v) =
      (P ∩ R) ∩ omissions f J v from by ext; simp [and_assoc]]
  split
  next hh =>
    have he := disjoint_iff_inter_eq_empty.mp (hh.symm.mono_left
      (show P ∩ R ⊆ R from inter_subset_right))
    simp [he]
  next =>
    rw [mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap v hv) (d.pos v hv)

end Witness

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
