import OmitStar
import CountLaw

/-!
# Integer spectrum bounds without a bound on the number of vertices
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

/-- A local condition on the weighted graph. A vertex having four
or more neighbors of ordinary degree at least four is allowed as long
as their total weight is at most two. -/
def sparseBoundary (H : Graph V) (W : Finset V) (w : V → ℝ) :=
  ∀ v ∈ W, (adj H (fourSites H W) v).card ≤ 3 ∨ deg H (fourSites H W) w v ≤ 2

theorem boundary_count (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (ht : T < (m:ℝ)+1) (hd : sparseBoundary H W w) (J : Finset I) :
    J.card ≤ 2^m := by
  by_contra! hh
  obtain ⟨n,_,R,_,a⟩ := (of_optima hw hr hc hi ho).extract_failure ht hh
  obtain ⟨v,hv,hv',hg⟩ := a.four_star hw hr hc ho
  rcases hd v hv with h|h
  · omega
  exact hg.not_ge h

theorem boundary_spectrum (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hd : sparseBoundary H W w) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  simpa [J] using boundary_count hw hr hc
    (show Injective (fun i : ↥J => i.val) from Subtype.val_injective)
    (fun i => mem_optimumCovers.mp i.property) (Nat.lt_floor_add_one T) hd univ

theorem weighted_two (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hd : ∀ v ∈ W, deg H W w v ≤ 2) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  refine boundary_spectrum hw hr hc fun v hv => Or.inr ?_
  exact (monotone_degree hw (filter_subset _ _) H v).trans (hd v hv)

theorem subcubic (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hd : ∀ v ∈ W, (adj H W v).card ≤ 3) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  refine boundary_spectrum hw hr hc fun v hv => Or.inl ?_
  exact (card_le_card (adj_up (filter_subset _ _) H v)).trans (hd v hv)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
