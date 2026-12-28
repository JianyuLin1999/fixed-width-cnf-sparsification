import TraceSixteen
import TraceFilter

/-!
# Deletion sets with few independent patterns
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

theorem trace_bound (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (he : ∀ r : ℕ, ∀ P ⊆ J, Failure W w f T P r → P.card ≤ 16) :
    J.card ≤ 2^⌊T⌋₊ := by
  by_contra! hn
  obtain ⟨r,_,P,hp,a⟩ := (of_optima hw hr hc hi ho).extract_failure (Nat.lt_floor_add_one _) hn
  exact (a.seventeen hw hr hc ho).not_ge (he r P hp a)

theorem trace_delete (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hd : LightPathFree H (W \ S) w) (hs : (restrictionWords H S).card ≤ 16) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  have ho (i : ↥J) : Pure H W w T i.val := mem_optimumCovers.mp i.property
  suffices h : (univ : Finset ↥J).card ≤ 2^⌊T⌋₊ by simpa [J] using h
  refine trace_bound hw hr hc Subtype.val_injective ho fun _ _ _ a => ?_
  exact (a.path_words hw hr hc ho hd).trans hs

theorem trace_delete_four (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hd : LightPathFree H (W \ S) w) (hs : S.card ≤ 4) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  refine trace_delete hw hr hc hd (le_trans (card_le_card (filter_subset _ _)) ?_)
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) hs

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
