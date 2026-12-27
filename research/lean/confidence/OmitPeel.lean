import OmitSpectrum

/-!
# Minimum degree on the varying vertices

At most two neighbors give at most one pair of omission patterns.
This would have to account for more than half the labels, but each
pair accounts for less than a quarter.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ} {m : ℕ}
variable {f : I → Finset V} {J : Finset I} {v₀ : V}

theorem Failure.min_three (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J) :
    3 ≤ (adj H (living W f J) v₀).card := by
  by_contra! hn
  have hq : 2*(omissions f J v₀).card < J.card := by
    exact_mod_cast a.row_half (mem_filter.mp hv).2
  have h := a.pair_capacity (adj_sub H _ v₀) (show J \ omissions f J v₀ ⊆ J from sdiff_subset)
    (by
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact omitted_neighbors_unit hw hr hc ho hv hi (by
        by_contra hh
        exact hn (mem_omissions.mpr ⟨hi,hh⟩)))
  have ht := h.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2
    (card_image_le.trans (show (adj H (living W f J) v₀).card ≤ 2 by omega))))
  rw [card_sdiff_of_subset (mem_filter.mp hv).2.sub.1,
    show Nat.choose 2 2 = 1 by decide,one_mul] at ht
  omega

theorem two_degenerate_count (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (ht : T < (m:ℝ)+1)
    (hd : ∀ U ⊆ W, U.Nonempty → ∃ v ∈ U, (adj H U v).card ≤ 2) (J : Finset I) :
    J.card ≤ 2^m := by
  by_contra! hh
  obtain ⟨n,_,R,_,a⟩ := (of_optima hw hr hc hi ho).extract_failure ht hh
  obtain ⟨v,hv,_⟩ := a.above_quarter
  obtain ⟨u,hu,hl⟩ := hd _ (living_ground W f R) ⟨v,hv⟩
  have hh' := a.min_three hw hr hc ho hu
  omega

theorem two_degenerate (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hd : ∀ U ⊆ W, U.Nonempty → ∃ v ∈ U, (adj H U v).card ≤ 2) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  simpa [J] using two_degenerate_count hw hr hc
    (show Injective (fun i : ↥J => i.val) from Subtype.val_injective)
    (fun i => mem_optimumCovers.mp i.property) (Nat.lt_floor_add_one T) hd univ

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
