import KeepSaturated

/-!
# The local obstruction is equivalent to failure of the finite augmentation axiom
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem maximize (hr : regular H W) (hw : U ⊆ W) (ht : saturated H U X)
    (hj : Legal H J) (hs : J ⊆ U) : J.card ≤ X.card := by
  let A := U.powerset.filter fun Y => saturated H U Y ∧ Y.card = X.card
  have hx : X ∈ A := mem_filter.mpr ⟨mem_powerset.mpr ht.1,ht,rfl⟩
  obtain ⟨Y,hy,hm⟩ := exists_min_image A (fun Y => (Y \ J).card) ⟨X,hx⟩
  obtain ⟨_,ht,hc⟩ := mem_filter.mp hy
  by_contra! hn
  have h : ¬J ⊆ Y := fun hsub => hn.not_ge ((card_le_card hsub).trans hc.le)
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  obtain ⟨u,hu,hk,hl⟩ := can_replace hr hw ht hj hs hv hv'
  have ht' := still_full hr hw ht (hs hv) hv' hu hl
  have hy' : (insert v Y).erase u ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ht'.1,ht',?_⟩
    rw [card_erase_of_mem (mem_insert_of_mem hu),card_insert_of_notMem hv',hc]
    omega
  apply (hm _ hy').not_gt
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_insert.mp (mem_erase.mp hx).2).resolve_left
      (fun hh => hx' (hh.symm ▸ hv)),hx'⟩
  exact fun hh => notMem_erase _ _ (mem_sdiff.mp (hh (mem_sdiff.mpr ⟨hu,hk⟩))).1

theorem regular_iff : regular H W ↔ augment H W := by
  refine ⟨?_,of_augment⟩
  intro hr I hi J hj hI hJ hlt
  by_contra! hn
  have ht : saturated H (I ∪ J) I := by
    refine ⟨subset_union_left,hI,fun v hv hk => hn v ?_ hk⟩
    exact (mem_union.mp hv).resolve_left hk
  exact hlt.not_ge (maximize hr (union_subset hi hj) ht hJ subset_union_right)

end
end Flagship.Containers.Routing.Persistence
