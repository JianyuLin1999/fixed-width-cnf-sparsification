import JointMass

/-!
# Neighborhood tests distinguishing the fibers of a trace partition
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U : Finset V} {w : V → ℝ} {T : ℝ} {v₀ u₀ : V}
variable {f : I → Finset V} {P Q J : Finset I} {i j k : I}

private theorem atom_neighbor (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∉ f i)
    (hu : u₀ ∈ adj H U v₀) : u₀ ∈ f i := by
  obtain ⟨x,hx,hf⟩ := touches.mp (ho i).2.2 _ (adj_mem.mp hu).2
  rcases mem_insert.mp hx with rfl|h
  · exact False.elim (hv hf)
  exact (mem_singleton.mp h) ▸ hf

/-- A positive test pays a unit of neighbor mass inside the reference cover. -/
theorem joint_atom_unit (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hp : P ∈ traceParts W f J i)
    (hv : v₀ ∈ living W f J \ f i) (hj : j ∈ P) (hvj : v₀ ∈ f j) :
    1 ≤ mass w (adj H (living W f J ∩ f i) v₀ \ f j) := by
  obtain ⟨hl,hi⟩ := mem_sdiff.mp hv
  refine (omitted_neighbors_unit hw hr hc ho hl ((traceParts_info hp).2.1 hj) hvj).trans
    (vol_mono hw ?_)
  intro u hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  obtain ⟨hu',he⟩ := adj_mem.mp hu
  exact mem_sdiff.mpr ⟨adj_mem.mpr ⟨mem_inter.mpr ⟨hu',atom_neighbor ho hi hu⟩,he⟩,hn⟩

/-- For a negative test all labels in the fiber contain the entire neighborhood. -/
theorem joint_atom_disjoint (ho : ∀ i, Pure H W w T (f i))
    (hp : P ∈ traceParts W f J i) (hv : v₀ ∈ living W f J \ f i)
    (hj : j ∈ P) (hvj : v₀ ∉ f j) :
    Disjoint (living W f P) (adj H (living W f J ∩ f i) v₀) := by
  refine disjoint_left.mpr fun u hu hn => ?_
  obtain ⟨k,hk⟩ := (mem_filter.mp hu).2.ne
  obtain ⟨hk,hku⟩ := mem_omissions.mp hk
  have ht : v₀ ∈ (living W f J \ f i) \ f j := mem_sdiff.mpr ⟨hv,hvj⟩
  rw [(traceParts_info hp).2.2 j hj k hk] at ht
  exact hku (atom_neighbor ho (mem_sdiff.mp ht).2 hn)

/-- Any pair of representatives of distinct fibers disagree on an external vertex. -/
theorem joint_atom_sep (hp : P ∈ traceParts W f J i) (hq : Q ∈ traceParts W f J i)
    (hne : P ≠ Q) (hj : j ∈ P) (hk : k ∈ Q) :
    ∃ v ∈ living W f J \ f i, ¬ (v ∈ f j ↔ v ∈ f k) := by
  by_contra h
  have he : traceKey W f J i j = traceKey W f J i k := by
    ext v
    simp only [traceKey,mem_sdiff]
    exact and_congr_right fun hv => not_congr (by_contra fun ht => h ⟨v,mem_sdiff.mpr hv,ht⟩)
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨b,_,rfl⟩ := mem_image.mp hq
  apply hne
  rw [((mem_filter.mp hj).2.symm.trans (he.trans (mem_filter.mp hk).2))]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
