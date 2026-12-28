import QuadDistribution

/-!
# Averaging all exterior tests over one distribution
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K : Finset I} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

variable {b c L : ℝ}

theorem pool_row (hs : K ⊆ J) (hk : K.Nonempty) (hv : v₀ ∈ pool W f J K) :
    RowAt f J (omissions f J v₀) ∧ Disjoint K (omissions f J v₀) := by
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hv
  obtain ⟨hw,hh⟩ := mem_core.mp hc
  have he : ¬ ∀ i ∈ J, v₀ ∈ f i := fun h => hn (mem_core.mpr ⟨hw,h⟩)
  push Not at he
  obtain ⟨i,hi,hvi⟩ := he
  obtain ⟨j,hj⟩ := hk
  exact ⟨⟨⟨filter_subset _ _,fun ht => (mem_omissions.mp (ht (hs hj))).2 (hh j hj)⟩,
    ⟨i,mem_omissions.mpr ⟨hi,hvi⟩⟩,v₀,rfl⟩,
    disjoint_left.mpr fun _ hi h => (mem_omissions.mp h).2 (hh _ hi)⟩

theorem Family.pool_demand (a : Family W w f T) (hr : RowAt f J R)
    (hs : K ⊆ R) (he : 21 ≤ (J \ R).card) :
    21 ≤ ∑ v ∈ pool W f J K, if Disjoint R (omissions f J v)
      then w v * ((omissions f J v).card : ℝ) else 0 := by
  have ht := a.count hr (Q:=J \ R) sdiff_subset
    (disjoint_left.mpr fun _ hi hh => (mem_sdiff.mp hh).2 hi)
  refine le_trans (by exact_mod_cast he : (21:ℝ) ≤ (J \ R).card) (ht.trans ?_)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (core_anti hs) Subset.rfl :
      pool W f J R ⊆ pool W f J K) (fun v _ _ => ?_))
  · refine sum_le_sum fun v hv => ?_
    rw [if_pos (hr.neighbor hv).2]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_right)) (a.pos v)
  split
  · exact mul_nonneg (a.pos v) (Nat.cast_nonneg _)
  · exact le_rfl

theorem Failure.average_demand (a : Failure W w f T J 5) (hn : J.card = 33)
    (hp : RowAt f J P) (hk : K = J \ (P ∪ Q))
    (hl : K.Nonempty) (hu : K.card ≤ 4) (d : Witness f J P Q K b) :
    21 ≤ ∑ v ∈ pool W f J K, w v * ((omissions f J v).card : ℝ) *
      d.avoid (omissions f J v) := by
  have h (v) (hv : v ∈ d.support) : 21 ≤ (J \ omissions f J v).card := by
    have hr := d.row v hv
    have hne : P ≠ omissions f J v := by
      obtain ⟨k,h⟩ := hl
      intro he
      have ht := d.through v hv h
      rw [← he] at ht
      rw [hk] at h
      exact (mem_sdiff.mp h).2 (mem_union_left _ ht)
    have h₁ := QuadDozen.eighthalf a hn hp hr hne
    have hs : omissions f J v ⊆ (P ∩ omissions f J v) ∪ K := by
      intro i hi
      by_cases h : i ∈ P
      · exact mem_union_left _ (mem_inter.mpr ⟨h,hi⟩)
      rw [hk]
      exact mem_union_right _ (mem_sdiff.mpr ⟨hr.sub.1 hi, fun t =>
        (mem_union.mp t).elim h (fun hq => disjoint_left.mp (d.away v hv) hq hi)⟩)
    have := (card_le_card hs).trans (card_union_le _ _)
    rw [card_sdiff_of_subset hr.sub.1]
    omega
  simp only [Witness.avoid,mul_sum]
  rw [sum_comm]
  calc
    (21:ℝ) = ∑ v ∈ d.support, 21 * d.prob v := by rw [←mul_sum,d.total,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun v hv => ?_
      refine (mul_le_mul_of_nonneg_right
        (a.fam.pool_demand (d.row v hv) (d.through v hv) (h v hv)) (d.pos v hv)).trans ?_
      rw [sum_mul]
      exact le_of_eq (sum_congr rfl fun u _ => by simp only [ite_mul,mul_ite,zero_mul,mul_zero])

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
