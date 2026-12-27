import OmitBalance
import OmitDegree
import OmitQuarter

/-!
# Every focused obstruction has degrees on both sides of two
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

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem Failure.low_degree (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (ho : ∀ i, Pure H W w T (f i)) :
    ∃ u ∈ living W f J, 1/4 < freq f J u ∧ deg H (living W f J) w u < 2 := by
  obtain ⟨v,hv,hf⟩ := a.above_quarter
  have hg : 1/4 < freq f J v := (lt_div_iff₀ a.labels).mpr (by linarith only [hf])
  exact ⟨v,hv,hg,a.quarter_degree hw ho hv hg.le⟩

theorem Failure.high_degree (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) :
    ∃ v ∈ living W f J, 2 < deg H (living W f J) w v := by
  obtain ⟨v,hv,_,hd⟩ := a.low_degree hw ho
  by_contra! h
  refine (full_balance hw hr hc ho a.labels).not_gt (sum_pos' ?_ ?_)
  · exact fun u hu => mul_nonneg (mul_pos (hw _) (a.freq_small hu)).le
      (sub_nonneg.mpr (h u hu))
  exact ⟨v,hv,mul_pos (mul_pos (hw v) (a.freq_small hv)) (sub_pos.mpr hd)⟩

theorem monotone_degree (hw : ∀ v, 0 < w v) (hs : A ⊆ W) (H : Graph V) (u : V) :
    deg H A w u ≤ deg H W w u := by
  refine vol_mono hw ?_
  intro v hv
  obtain ⟨hv,he⟩ := adj_mem.mp hv
  exact adj_mem.mpr ⟨hs hv,he⟩

theorem living_ground (W : Finset V) (f : I → Finset V) (J : Finset I) :
    living W f J ⊆ W := filter_subset _ _

/-- No degree hypothesis on vertices whose membership is fixed. -/
theorem low_spectrum (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (ht : T < (m:ℝ)+1) (hd : ∀ v ∈ living W f J, deg H (living W f J) w v ≤ 2) :
    J.card ≤ 2^m := by
  by_contra! hh
  obtain ⟨n,_,R,hs,a⟩ := (of_optima hw hr hc hi ho).extract_failure ht hh
  obtain ⟨v,hv,hg⟩ := a.high_degree hw hr hc ho
  exact hg.not_ge ((monotone_degree hw (living_sub hs) H v).trans
    (hd v (living_sub hs hv)))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
