import QuadWitnessBill

/-!
# Discarding empty traces and normalizing the remaining witnesses
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K : Finset I} {U X : Finset V} {b c : ℝ} {v₀ : V}

theorem Family.witness_normalize (a : Family W w f T)
    (hq : RowAt f J Q) (hx : extra W w f J Q < 3/2)
    (hp : RowAt f J P) (hd : Disjoint Q P)
    (hb : 0 < b) (hm : 1/2 < mass w (allDonors W f J P Q K))
    (hv : b * mass w (allDonors W f J P Q K) ≤ mass w (allDonors W f J P Q K) - 1/2) :
    Nonempty (Witness f J P Q K b) := by
  let U := allDonors W f J P Q K
  let X := U.filter fun v => (P ∩ omissions f J v).Nonempty
  have hu : U ⊆ pool W f J Q := (filter_subset _ _).trans (filter_subset _ _)
  have hs : X ⊆ U := filter_subset _ _
  have hh (i) (hi : i ∈ P) : U \ f i ⊆ X \ f i := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,i,
      mem_inter.mpr ⟨hi,mem_omissions.mpr ⟨hp.sub.1 hi,hv'⟩⟩⟩,hv'⟩
  have h₁ (i) (hi : i ∈ P) : mass w U - 1/2 < mass w (X \ f i) :=
    (a.witness_demand hq hx hp hd hu i hi).trans_le (a.mono (hh i hi))
  have h₀ : 0 < mass w X := by
    obtain ⟨i,hi⟩ := hp.ne
    exact lt_of_lt_of_le (lt_trans (sub_pos.mpr hm) (h₁ i hi)) (a.mono sdiff_subset)
  refine ⟨X,(fun v => w v / mass w X),fun v _ => div_nonneg (a.pos v) h₀.le,?_,
    fun _ h => (hq.neighbor (hu (hs h))).1,fun _ h => (hq.neighbor (hu (hs h))).2,
    fun _ h => (mem_filter.mp (hs h)).2,fun _ h => (mem_filter.mp h).2,?_⟩
  · rw [←sum_div]
    exact div_self h₀.ne'
  intro i hi
  have he : X.filter (fun v => i ∈ omissions f J v) = X \ f i := by
    ext v
    simp [mem_omissions,hp.sub.1 hi]
  rw [←sum_filter,he,←sum_div]
  exact (le_div_iff₀ h₀).mpr ((mul_le_mul_of_nonneg_left (a.mono hs) hb.le).trans
    (hv.trans (h₁ i hi).le))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
