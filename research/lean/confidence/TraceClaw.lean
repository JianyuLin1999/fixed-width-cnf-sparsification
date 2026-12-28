import TraceClawEdge

/-!
# The integer spectrum when no edge supports a light claw in both directions
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I} {i j : I} {m : ℕ}
variable {u₀ v₀ x y z : V}

/-- Neither endpoint of an edge may use the other as a leaf of a light
claw if the reverse choice is possible. -/
def NoFacingLightClaws (H : Graph V) (W : Finset V) (w : V → ℝ) : Prop :=
  ∀ v x, LightClawAt H W w v x → LightClawAt H W w x v → False

/-- Centers of claws of leaf weight below two form an independent set
in the graph of two-element edges. -/
def IndependentLightCenters (H : Graph V) (W : Finset V) (w : V → ℝ) : Prop :=
  ∀ v x, (∃ y, LightClawAt H W w v y) → (∃ z, LightClawAt H W w x z) →
    v ≠ x → ({v,x} : Finset V) ∉ H

def ClawFree (H : Graph V) (W : Finset V) : Prop :=
  ∀ v x y z, ¬ClawAt H W v x y z

/-- Every focused obstruction contains an edge that serves as a
center-to-leaf edge of two oppositely oriented light claws. -/
theorem Failure.facing_claws (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) :
    ∃ v x, LightClawAt H W w v x ∧ LightClawAt H W w x v := by
  obtain ⟨v,hv,_,hd⟩ := a.low_degree hw ho
  obtain ⟨x,hx,hq⟩ := a.claw_neighbor hw hr hc ho hv hd
  obtain ⟨hl,he⟩ := adj_mem.mp hx
  have hg := a.quarter_degree hw ho hl hq.le
  exact ⟨v,x,a.claw_edge hw hr hc ho hv hd hx,
    a.claw_edge hw hr hc ho hl hg (adj_mem.mpr ⟨hv,by rwa [pair_comm]⟩)⟩

theorem NoFacingLightClaws.spectrum (h : NoFacingLightClaws H W w)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  have ho : ∀ i : ↥J, Pure H W w T i.val := fun i => mem_optimumCovers.mp i.property
  by_contra! hh
  have hm : 2^⌊T⌋₊ < (univ : Finset ↥J).card := by simpa [J] using hh
  obtain ⟨_,_,_,_,a⟩ := (of_optima hw hr hc Subtype.val_injective ho).extract_failure
    (Nat.lt_floor_add_one T) hm
  obtain ⟨v,x,hv,hx⟩ := a.facing_claws hw hr hc ho
  exact h v x hv hx

theorem IndependentLightCenters.no_facing (h : IndependentLightCenters H W w) :
    NoFacingLightClaws H W w := by
  intro v x hv hx
  have hh := h v x ⟨x,hv⟩ ⟨v,hx⟩
  obtain ⟨y,z,ht,_⟩ := hv
  exact hh ht.2.2.2.2.1.symm (adj_mem.mp ht.2.1).2

theorem IndependentLightCenters.spectrum (h : IndependentLightCenters H W w)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ :=
  h.no_facing.spectrum hw hr hc

theorem heavy_claws_spectrum
    (h : ∀ v x y z, ClawAt H W v x y z → 2 ≤ w x + w y + w z)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  refine NoFacingLightClaws.spectrum ?_ hw hr hc
  rintro v x ⟨y,z,ht,hq⟩ _
  exact hq.not_ge (h _ _ _ _ ht)

theorem ClawFree.spectrum (h : ClawFree H W)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  refine NoFacingLightClaws.spectrum ?_ hw hr hc
  rintro v x ⟨y,z,ht,_⟩ _
  exact h v x y z ht

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
