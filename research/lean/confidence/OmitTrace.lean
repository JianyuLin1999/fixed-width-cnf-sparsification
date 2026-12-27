import OmitTraceDegree
import OmitHigh

/-!
# Injective traces outside one optimal cover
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

theorem trace_injOn (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hinj : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hd : ∀ v ∈ highSites H (living W f J) w,
      deg H (highSites H (living W f J) w) w v < 1) :
    Set.InjOn (fun j => (living W f J \ f i) \ f j) (J : Set I) := by
  let L := living W f J
  have aux {j k : I} (hj : j ∈ J) (hk : k ∈ J)
      (h : (L \ f i) \ f j = (L \ f i) \ f k) : f j ⊆ f k := by
    have he (v : V) (hv : v ∈ L) (hn : v ∉ f i) : v ∈ f j ↔ v ∈ f k := by
      have ht : v ∈ (L \ f i) \ f j ↔ v ∈ (L \ f i) \ f k := by rw [h]
      apply not_iff_not.mp
      simpa [hv,hn] using ht
    have hs : (L ∩ f k) \ f j ⊆ highSites H L w := by
      intro u hu
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hu).1).1,
        (trace_degree hw hr hc ho hi hk hj (fun v hv hn => (he v hv hn).symm) hu).2⟩
    intro v hv
    by_contra hn
    have hl : v ∈ L := mem_filter.mpr ⟨(ho j).1 hv,⟨filter_subset _ _,
      fun ht => (mem_omissions.mp (ht hj)).2 hv⟩,⟨k,mem_omissions.mpr ⟨hk,hn⟩⟩,v,rfl⟩
    have ha : v ∈ (L ∩ f j) \ f k := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hl,hv⟩,hn⟩
    obtain ⟨h₁,h₂⟩ := trace_degree hw hr hc ho hi hj hk he ha
    exact (hd v (mem_filter.mpr ⟨hl,h₂⟩)).not_ge (h₁.trans (monotone_degree hw hs H v))
  intro j hj k hk h
  exact hinj (Subset.antisymm (aux hj hk h) (aux hk hj h.symm))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
