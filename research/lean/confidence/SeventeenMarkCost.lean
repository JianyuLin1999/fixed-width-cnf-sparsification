import SplitActive

/-!
# Counting charges indexed by a row and an outside label

The index type keeps repeated choices of the same row and label distinct.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v l
variable {V : Type u} [DecidableEq V] {I : Type v} {M : Type l}
variable {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I} {S : Finset M}
variable {A : M → Finset I} {j : M → I} {p : M → ℝ}

/-- A donor avoids the indicated row and contains its external marker. -/
def markerHits (S : Finset M) (A : M → Finset I) (j : M → I) (C : Finset I) :=
  S.filter fun k => Disjoint (A k) C ∧ j k ∈ C

/-- A marker is charged the mass of the donors that hit it. -/
theorem Family.marker_sum (h : Family W w f T)
    (ha : ∀ k ∈ S, RowAt f J (A k)) (hj : ∀ k ∈ S, j k ∈ J \ A k)
    (hp : ∀ k ∈ S, 0 ≤ p k) :
    ∑ k ∈ S, p k ≤ ∑ v ∈ living W f J, w v *
      ∑ k ∈ markerHits S A j (omissions f J v), p k := by
  simp only [markerHits,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hi,hn⟩ := mem_sdiff.mp (hj k hk)
  have hs := ha k hk
  have hz : 1 ≤ mass w ((living W f J).filter fun v =>
      Disjoint (A k) (omissions f J v) ∧ j k ∈ omissions f J v) := by
    have he := h.charge hs hi hn
    rw [←pool_charge hi] at he
    refine he.trans (h.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨hr,hd⟩ := hs.neighbor hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,hr⟩,
      hd,mem_omissions.mpr ⟨hi,hv'⟩⟩
  have he := mul_le_mul_of_nonneg_right hz (hp k hk)
  rw [one_mul,mass,sum_filter,sum_mul] at he
  simpa only [ite_mul,mul_ite,zero_mul,mul_zero] using he

/-- Double-counting the purchases of varying vertices. This upper bound
needs only the common price cap, with no graph assumptions. -/
theorem Family.marker_cost (h : Family W w f T) (J : Finset I) :
    ∑ v ∈ living W f J, w v * ((J.card - (omissions f J v).card : ℕ) : ℝ) ≤
      J.card * left W w f T J := by
  have eq (v : V) : J.card - (omissions f J v).card =
      (J.filter fun i => v ∈ f i).card := by
    rw [←card_sdiff_of_subset (show omissions f J v ⊆ J from filter_subset _ _)]
    congr 1
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  simp only [eq,←sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ J, left W w f T J := by
      refine sum_le_sum fun i hi => ?_
      rw [←sum_filter]
      refine le_trans (h.mono (S:=f i \ core W f J) ?_) ?_
      · intro v hv
        obtain ⟨hv,hf⟩ := mem_filter.mp hv
        obtain ⟨k,hk⟩ := (mem_filter.mp hv).2.ne
        obtain ⟨hk,hn⟩ := mem_omissions.mp hk
        exact mem_sdiff.mpr ⟨hf,fun hc => hn (core_in hk hc)⟩
      · have hh : mass w (f i \ core W f J) + mass w (core W f J) ≤ T :=
          (sum_sdiff (core_in hi)).le.trans (h.weight i)
        exact le_sub_iff_add_le.mpr hh
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
