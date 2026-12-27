import OmitValenceLink

/-!
# Two unit charges from coincident traces

If j and k agree outside the reference cover i, a vertex covered by
j but omitted by k is covered by i. The neighbors omitted by i and
those omitted by j then give two disjoint units of weight.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ} {a : V}
variable {f : I → Finset V} {J : Finset I} {i j k : I}

def highSites (H : Graph V) (W : Finset V) (w : V → ℝ) :=
  W.filter fun v => 2 ≤ deg H W w v

theorem trace_degree (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hj : j ∈ J) (_hk : k ∈ J)
    (he : ∀ v ∈ living W f J, v ∉ f i → (v ∈ f j ↔ v ∈ f k))
    (ha : a ∈ (living W f J ∩ f j) \ f k) :
    1 ≤ deg H ((living W f J ∩ f k) \ f j) w a ∧ 2 ≤ deg H (living W f J) w a := by
  let N := adj H (living W f J) a
  obtain ⟨ha,hk⟩ := mem_sdiff.mp ha
  obtain ⟨hv,hj'⟩ := mem_inter.mp ha
  have hi' : a ∈ f i := by
    by_contra hn
    exact hk ((he a hv hn).mp hj')
  have hn (u : V) (hu : u ∈ N) : u ∈ f k := by
    obtain ⟨x,hx,hf⟩ := touches.mp (ho k).2.2 _ (adj_mem.mp hu).2
    rcases mem_insert.mp hx with rfl|h
    · exact False.elim (hk hf)
    exact (mem_singleton.mp h) ▸ hf
  have h₁ : 1 ≤ mass w (N \ f i) := omitted_neighbors_unit hw hr hc ho hv hi hi'
  have h₂ : 1 ≤ mass w (N \ f j) := omitted_neighbors_unit hw hr hc ho hv hj hj'
  constructor
  · refine h₂.trans (vol_mono hw ?_)
    intro u hu
    obtain ⟨hu,ho'⟩ := mem_sdiff.mp hu
    obtain ⟨hl,hg⟩ := adj_mem.mp hu
    exact adj_mem.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hl,hn u hu⟩,ho'⟩,hg⟩
  have hd : Disjoint (N \ f i) (N \ f j) := by
    refine disjoint_left.mpr fun u hui huj => ?_
    obtain ⟨hu,ho'⟩ := mem_sdiff.mp hui
    exact (mem_sdiff.mp huj).2 ((he u (adj_mem.mp hu).1 ho').mpr (hn u hu))
  have hs : (N \ f i) ∪ (N \ f j) ⊆ N := union_subset sdiff_subset sdiff_subset
  have ht : mass w (N \ f i) + mass w (N \ f j) ≤ mass w N :=
    (vol_add hd w).symm.le.trans (vol_mono hw hs)
  change 2 ≤ mass w N
  linarith only [h₁,h₂,ht]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
