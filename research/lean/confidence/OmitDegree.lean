import SplitCapMass
import SplitWidthMinimal
import CountPatchLink

/-!
# The actual weighted degree of a vertex with a frequent omission pattern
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

theorem living_mem (hv : v₀ ∈ living W f J) :
    v₀ ∈ W ∧ v₀ ∉ core W f J := by
  obtain ⟨hh,hp⟩ := mem_filter.mp hv
  obtain ⟨j,hj⟩ := hp.ne
  obtain ⟨hj,hv⟩ := mem_omissions.mp hj
  exact ⟨hh,fun h => hv (core_in hj h)⟩

theorem row_degree_le (ho : ∀ i, Pure H W w T (f i)) (hw : ∀ v, 0 < w v)
    (hv : v₀ ∈ living W f J) :
    deg H (living W f J) w v₀ ≤ extra W w f J (omissions f J v₀) := by
  obtain ⟨hh,hp⟩ := mem_filter.mp hv
  have hb : v₀ ∈ bloc W f J (omissions f J v₀) := mem_filter.mpr ⟨hh,rfl⟩
  refine vol_mono hw ?_
  intro u hu
  obtain ⟨hu,he⟩ := adj_mem.mp hu
  obtain ⟨hw',hn⟩ := living_mem hu
  refine mem_sdiff.mpr ⟨?_,hn⟩
  by_contra hn'
  exact hp.bloc_isolated ho hb (mem_sdiff.mpr ⟨hw',hn'⟩) he

theorem Failure.freq_small (a : Failure W w f T J m) (hv : v₀ ∈ living W f J) :
    0 < 1 - 2 * freq f J v₀ := by
  have hh := a.row_half (mem_filter.mp hv).2
  rw [freq,←mul_div_assoc]
  exact sub_pos.mpr ((div_lt_one a.labels).mpr hh)

theorem Failure.quarter_degree (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (ho : ∀ i, Pure H W w T (f i))
    (hv : v₀ ∈ living W f J) (hg : 1/4 ≤ freq f J v₀) :
    deg H (living W f J) w v₀ < 2 := by
  refine (row_degree_le ho hw hv).trans_lt ?_
  by_contra! hh
  have hp := (mem_filter.mp hv).2
  have ht := a.prior (by decide : 0 < 2) hp.sub.1 hp.ne
    (by simpa using left_drop (T:=T) hp hh)
  have hu : 4*((omissions f J v₀).card:ℝ) < J.card := by exact_mod_cast ht
  unfold freq at hg
  linarith only [hu,(le_div_iff₀ a.labels).mp hg]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
