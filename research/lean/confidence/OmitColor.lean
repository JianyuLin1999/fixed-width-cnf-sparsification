import OmitStrict
import OmitSpectrum

/-!
# The integer spectrum for bipartite graphs with optional singleton edges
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

theorem Failure.no_color (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (colour : V → Bool)
    (he : ∀ u ∈ living W f J, ∀ v ∈ living W f J,
      ({u,v} : Finset V) ∈ H → u ≠ v → colour u ≠ colour v) : False := by
  let L := living W f J
  let A := L.filter fun v => colour v = true
  have ha : A ⊆ L := filter_subset _ _
  have hd (u : V) (hu : u ∈ L) (v : V) (hv : v ∈ L)
      (h : ({u,v} : Finset V) ∈ H) : colour u ≠ colour v := by
    refine he u hu v hv h ?_
    rintro rfl
    obtain ⟨i,hi⟩ := (mem_filter.mp hu).2.ne
    obtain ⟨x,hx,hc⟩ := touches.mp (ho i).2.2 _ h
    exact (mem_omissions.mp hi).2 ((show x = u by simpa using hx) ▸ hc)
  have hl := a.half_mass hw hr hc ho ha fun u hu v hv h =>
    hd u (ha hu) v (ha hv) h ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have hb (u : V) (hu : u ∈ L \ A) : colour u = false :=
    Bool.eq_false_iff.mpr fun h => (mem_sdiff.mp hu).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩)
  have hh := a.half_mass hw hr hc ho (show L \ A ⊆ L from sdiff_subset) fun u hu v hv h =>
    hd u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 h ((hb u hu).trans (hb v hv).symm)
  have ht : living W f J \ (L \ A) ⊆ A :=
    fun u hu => Classical.byContradiction fun hn =>
      (mem_sdiff.mp hu).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,hn⟩)
  exact hl.not_ge (hh.le.trans (vol_mono hw ht))

theorem bipartite (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (colour : V → Bool)
    (he : ∀ u ∈ W, ∀ v ∈ W, ({u,v} : Finset V) ∈ H → u ≠ v → colour u ≠ colour v) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  have ho : ∀ i : ↥J, Pure H W w T i.val := fun i => mem_optimumCovers.mp i.property
  by_contra! h
  have hm : 2^⌊T⌋₊ < (univ : Finset ↥J).card := by simpa [J] using h
  obtain ⟨_,_,_,_,a⟩ := (of_optima hw hr hc Subtype.val_injective ho).extract_failure
    (Nat.lt_floor_add_one T) hm
  exact a.no_color hw hr hc ho colour fun u hu v hv =>
    he u (mem_filter.mp hu).1 v (mem_filter.mp hv).1

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
