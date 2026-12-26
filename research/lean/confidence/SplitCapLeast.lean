import SplitCapOutside
import SplitSpreadCount

/-!
# The large row receiving the fewest incidences per label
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

theorem Failure.minimum_feed (a : Failure W w f T J m) (v : V)
    (hv : v ∈ large W f J) (hm : ∀ u ∈ large W f J, feed W w f J v ≤ feed W w f J u) :
    let L := large W f J
    let M := feed W w f J v
    let C := 2 - skewMass w f J (minor W f J)
    ∃ D : ℝ, mass w L - left W w f T J ≤ D ∧
      M*mass w L ≤ 5*skewMass w f J (minor W f J) ∧
      (C - 4*M)*D + 2*M*mass w L ≤ 10*skewMass w f J (minor W f J) := by
  intro L M C
  obtain ⟨i,hi,h⟩ := a.second_witness hv
  refine ⟨mass w (L \ f i),?_,?_,?_⟩
  · have hb := a.active_price hi (show L ⊆ living W f J from filter_subset _ _)
    have he : mass w (L \ f i) + mass w (L ∩ f i) = mass w L := by
      unfold mass
      rw [←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
        sdiff_union_inter]
    linarith only [hb,he]
  · refine le_trans ?_ a.feed_sum
    rw [mass,mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hm u hu) (a.fam.pos u)
  have hx (u) (hu : u ∈ L) : 0 ≤ 2*w u*(feed W w f J u-M) :=
    mul_nonneg (mul_nonneg (by norm_num) (a.fam.pos _)) (sub_nonneg.mpr (hm u hu))
  have h₁ : (C-4*M)*mass w (L \ f i) ≤
      ∑ u ∈ L, 2*w u*(feed W w f J u-M) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show L \ f i ⊆ L from sdiff_subset) (fun u hu _ => hx u hu))
    rw [mass,mul_sum]
    refine sum_le_sum fun u hu => ?_
    have hk : C ≤ 2*M + 2*feed W w f J u := by
      unfold C M
      linarith only [h u hu]
    linarith only [mul_le_mul_of_nonneg_left hk (a.fam.pos u)]
  have h₂ : (∑ u ∈ L, 2*w u*(feed W w f J u-M)) + 2*M*mass w L =
      2*∑ u ∈ L, w u * feed W w f J u := by
    rw [mass,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  have h₃ : (∑ u ∈ L, w u * feed W w f J u) ≤ 5*skewMass w f J (minor W f J) :=
    a.feed_sum
  linarith only [h₁,h₂,h₃]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
