import DelayQuote

/-!
# A weighted pointwise estimate without a small-price loss
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

open Filter Topology

theorem finite_drift [Fintype V] (hw : ∀ v, 0 ≤ w v) (hr : ranked H univ r)
    (ht : Costly H w T) (hs : Erasure.scale r ≤ s) :
    T*score univ H w s ∅ ≤ drift univ H w s := by
  have hn : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hc : Continuous (fun u => score univ H u s ∅) := by
    simp_rw [score_zero]
    exact (continuous_survive H univ s).pow _
  have hd : Continuous (fun u => drift univ H u s) := by
    unfold drift score mean Profile.line odds
    fun_prop
  have he : Continuous (fun q : ℝ => exp (-(s*q))^r*T) := by fun_prop
  have ha := (he.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  have hl := ha.mul (hc.continuousAt.tendsto.comp (grid_tends hw))
  have hu := hd.continuousAt.tendsto.comp (grid_tends hw)
  have hh := le_of_tendsto_of_tendsto hl hu (by
    filter_upwards [self_mem_nhdsWithin] with q hq using grid_drift hw hr ht hq hs)
  simpa using hh

variable [DecidableEq I] {u : I → ℝ}

theorem map_score (e : V ↪ I) (he : ∀ v, u (e v) = w v)
    (W : Finset V) (H : Graph V) (s : ℝ) (X : Finset V) :
    score (W.map e) (renamed e H) u s (X.map e) = score W H w s X := by
  rw [score,score,rename_law e he]
  refine congrArg (fun z : ℝ => z^96) (Profile.same ?_ _ _)
  intro Y _
  have hh : Legal (renamed e H) ((X ∪ Y).map e) ↔ Legal H (X ∪ Y) := by
    simp [Legal,renamed,map_subset_map]
  simp only [okay,←map_union,hh]

theorem map_drift (e : V ↪ I) (he : ∀ v, u (e v) = w v)
    (W : Finset V) (H : Graph V) (s : ℝ) :
    drift (W.map e) (renamed e H) u s = drift W H w s := by
  rw [drift,drift,sum_map]
  refine sum_congr rfl fun v _ => ?_
  have hf := map_score e he W H s ∅
  have hg := map_score e he W H s {v}
  simp only [map_empty,map_singleton] at hf hg
  rw [hf,hg,he]

end
end Flagship.Containers.Routing.Delay
