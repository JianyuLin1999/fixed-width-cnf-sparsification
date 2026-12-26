import SplitSpreadFreq
import SplitCount

/-!
# Mass, incidence and the common intersection
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def skewMass (w : V → ℝ) (f : I → Finset V) (J : Finset I) (A : Finset V) : ℝ :=
  ∑ v ∈ A, w v * (1 - 2*freq f J v)

theorem Failure.active_price (a : Failure W w f T J m) (hi : i ∈ J)
    (hs : A ⊆ living W f J) : mass w (A ∩ f i) ≤ left W w f T J := by
  have hd : Disjoint (A ∩ f i) (core W f J) := by
    apply disjoint_left.mpr
    intro v hv hc
    obtain ⟨k,hk⟩ := (mem_filter.mp (hs (mem_inter.mp hv).1)).2.ne
    obtain ⟨hk,hn⟩ := mem_omissions.mp hk
    exact hn (core_in hk hc)
  rw [left,le_sub_iff_add_le]
  unfold mass
  rw [←sum_union hd]
  exact (a.fam.mono (union_subset inter_subset_right (core_in hi))).trans (a.fam.weight i)

theorem Failure.weighted_out (a : Failure W w f T J m) (U : Finset V) :
    (∑ i ∈ J, mass w (U \ f i)) =
      (J.card:ℝ) * ∑ v ∈ U, w v * freq f J v := by
  rw [incidences (Subset.refl J),mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [inter_eq_right.mpr (show omissions f J v ⊆ J from filter_subset _ _),freq]
  have hn := a.labels
  field_simp

theorem Failure.cost_balance (a : Failure W w f T J m) :
    skewMass w f J (living W f J) ≤ 2*left W w f T J - mass w (living W f J) := by
  let L := living W f J
  have hp (i) (hi : i ∈ J) :
      mass w L - left W w f T J ≤ mass w (L \ f i) := by
    have he := a.active_price hi (show L ⊆ living W f J from Subset.rfl)
    have hg : mass w (L \ f i) + mass w (L ∩ f i) = mass w L := by
      unfold mass
      rw [←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
        sdiff_union_inter]
    linarith only [he,hg]
  have hv := sum_le_sum hp
  rw [a.weighted_out L,sum_const,nsmul_eq_mul] at hv
  have hc := le_of_mul_le_mul_left hv a.labels
  have hh : skewMass w f J L = mass w L - 2*∑ v ∈ L, w v * freq f J v := by
    rw [skewMass,mass,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change skewMass w f J L ≤ 2*left W w f T J - mass w L
  linarith only [hc,hh]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
