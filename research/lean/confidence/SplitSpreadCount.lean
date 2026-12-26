import SplitSpreadMinor

/-!
# Charging all large rows to the minor rows
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- For a fixed minor point, all large points that it feeds are contained
in its own pool. The disjointness of omission rows is symmetric. -/
theorem minor_receivers {u : V} (hu : u ∈ minor W f J) :
    ((large W f J).filter fun v => u ∈ pool W f J (omissions f J v)) ⊆
      pool W f J (omissions f J u) := by
  intro v hv
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  obtain ⟨hw,hr⟩ := mem_filter.mp (mem_filter.mp hv).1
  have hs := (mem_filter.mp (mem_sdiff.mp hu).1).2
  exact hs.in_pool hr (hr.neighbor hp).2.symm (mem_filter.mpr ⟨hw,rfl⟩)

theorem Failure.feed_sum (a : Failure W w f T J m) :
    ∑ v ∈ large W f J, w v * feed W w f J v ≤
      5 * (∑ u ∈ minor W f J, w u * (1 - 2*freq f J u)) := by
  have he (v : V) : w v * feed W w f J v =
      ∑ u ∈ minor W f J, if u ∈ pool W f J (omissions f J v)
        then w v * (w u * freq f J u) else 0 := by
    have ht : minor W f J ∩ pool W f J (omissions f J v) =
        (minor W f J).filter fun u => u ∈ pool W f J (omissions f J v) := by
      ext u
      simp
    rw [feed,ht,mul_sum,sum_filter]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [←sum_filter,←sum_mul]
  have hf : 0 ≤ freq f J u := by unfold freq;positivity
  refine (mul_le_mul_of_nonneg_right (a.fam.mono (minor_receivers hu))
    (mul_nonneg (a.fam.pos u) hf)).trans ?_
  change extra W w f J (omissions f J u) * (w u * freq f J u) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (a.minor_price hu) (a.fam.pos u)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
