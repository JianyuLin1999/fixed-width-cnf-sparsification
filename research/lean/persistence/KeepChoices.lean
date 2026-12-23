import KeepIndependence
import BlockFresh

/-!
# Minimal hitting sets of a family enlarged by a disjoint row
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

open Transversal

theorem avoids (ha : ∀ F ∈ H, Disjoint E F) (hr : R ∈ terms H W) : Disjoint E R := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨F,hf,ht⟩ := Transversal.Stability.used (terms_ready H W _ hr).2 hw
  exact disjoint_left.mp (ha _ hf) hv ht

theorem remove_new (ha : ∀ F ∈ H, Disjoint E F) (hv : v ∈ E) :
    Transversal.remaining (insert E H) v = H := by
  ext F
  rw [Transversal.remaining,mem_filter,mem_insert]
  exact ⟨fun h => h.1.resolve_left fun he => h.2 (he.symm ▸ hv),
    fun h => ⟨Or.inr h,disjoint_left.mp (ha F h) hv⟩⟩

theorem insert_choice (ha : ∀ F ∈ H, Disjoint E F) (hs : E ⊆ W)
    (hv : v ∈ E) (hr : R ∈ terms H W) : insert v R ∈ terms (insert E H) W := by
  have hm := (terms_ready H W _ hr).2
  have hn := disjoint_left.mp (avoids ha hr) hv
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (hs hv)
    (terms_ready H W _ hr).1),extend (by rw [remove_new ha hv];exact hm.1),fun S ht hh => ?_⟩
  obtain ⟨u,hu,hv'⟩ := not_disjoint_iff.mp (hh E (mem_insert_self ..))
  have he := (mem_insert.mp (ht hv')).resolve_right (disjoint_left.mp (avoids ha hr) hu)
  subst u
  have hy := meets_true hh v
  rw [remove_new ha hv] at hy
  have hx : S.erase v ⊆ R := (erase_subset_erase v ht).trans (by rw [erase_insert hn])
  exact Subset.antisymm ht (insert_subset hv' ((hm.2 _ hx hy).symm.subset.trans (erase_subset ..)))

theorem all_choices (ha : ∀ F ∈ H, Disjoint E F) (hs : E ⊆ W) :
    terms (insert E H) W = (E ×ˢ terms H W).image fun i => insert i.1 i.2 := by
  ext R
  constructor
  · intro hr
    obtain ⟨ht,hm⟩ := terms_ready _ _ _ hr
    obtain ⟨v,hv,h⟩ := not_disjoint_iff.mp (hm.1 E (mem_insert_self ..))
    have he := erase_minimal hm h
    rw [remove_new ha hv] at he
    exact mem_image.mpr ⟨(v,R.erase v),mem_product.mpr ⟨hv,mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans ht),he⟩⟩,insert_erase h⟩
  intro hr
  obtain ⟨⟨v,X⟩,hh,rfl⟩ := mem_image.mp hr
  exact insert_choice ha hs (mem_product.mp hh).1 (mem_product.mp hh).2

end
end Flagship.Containers.Routing.Persistence
