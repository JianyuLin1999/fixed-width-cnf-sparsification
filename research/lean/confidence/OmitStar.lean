import OmitWitness
import OmitValence

/-!
# Neighboring high and low degrees in a focused obstruction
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

/-- The frequency split and the weighted degree split can be
witnessed on one edge of the original graph. -/
theorem Failure.crossing (a : Failure W w f T J m) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i)) :
    ∃ v ∈ living W f J, ∃ u ∈ living W f J, ({v,u} : Finset V) ∈ H ∧
      2 < deg H (living W f J) w v ∧ deg H (living W f J) w u < 2 ∧
      freq f J v < 1/4 ∧ 1/4 < freq f J u ∧ 1/2 < freq f J v + freq f J u := by
  let L := living W f J
  let A := L.filter fun u => deg H L w u ≤ 2
  have ha : A ⊆ L := filter_subset _ _
  have hd : ∀ u ∈ A, deg H L w u ≤ 2 := fun u hu => (mem_filter.mp hu).2
  obtain ⟨x,hx,_,hx'⟩ := a.low_degree hw ho
  obtain ⟨v,hv,hc'⟩ := a.cut_witness hw hr hc ho ha hd
    ⟨x,mem_filter.mpr ⟨hx,hx'.le⟩,hx'⟩
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  have hg : 2 < deg H L w v := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hv,h⟩)
  obtain ⟨u,hu,he,hf⟩ := edge_witness hw hc'
  have hv' : freq f J v < 1/4 := lt_of_not_ge fun h =>
    hg.not_ge (a.quarter_degree hw ho hv h).le
  have hu' : 1/4 < freq f J u := by linarith only [hf,hv']
  exact ⟨v,hv,u,ha hu,he,hg,a.quarter_degree hw ho (ha hu) hu'.le,hv',hu',hf⟩

def fourSites (H : Graph V) (W : Finset V) :=
  W.filter fun u => 4 ≤ (adj H W u).card

theorem adj_up (ha : A ⊆ W) (H : Graph V) (v : V) :
    adj H A v ⊆ adj H W v := by
  intro u hu
  obtain ⟨hu,he⟩ := adj_mem.mp hu
  exact adj_mem.mpr ⟨ha hu,he⟩

/-- At the high endpoint, even the neighbors that have ordinary
degree at least four contribute more than two in total. -/
theorem Failure.four_star (a : Failure W w f T J m) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i)) :
    ∃ v ∈ W, 4 ≤ (adj H (fourSites H W) v).card ∧ 2 < deg H (fourSites H W) w v := by
  obtain ⟨v,hv,hd⟩ := a.high_degree hw hr hc ho
  have hs := living_ground W f J
  have ht : adj H (living W f J) v ⊆ adj H (fourSites H W) v := by
    intro u hu
    obtain ⟨hu,he⟩ := adj_mem.mp hu
    refine adj_mem.mpr ⟨mem_filter.mpr ⟨hs hu,?_⟩,he⟩
    exact (a.near_high hw hr hc ho hv hu he hd.le).trans (card_le_card (adj_up hs H u))
  exact ⟨v,hs hv,(a.self_high hw hr hc ho hv hd.le).trans (card_le_card ht),
    hd.trans_le (vol_mono hw ht)⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
