import KeepPivotLaw

/-!
# A simultaneous exchange with every other vertex forces a complete star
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

theorem full_options (hb : Based H W) (hy : Legal H Y) (hs : Y ⊆ W) (hu : u ∈ Y)
    (ht : optionAt H W Y u (W.erase u)) :
    trim H = spokes u (W.erase u) := by
  have hf : W.erase u ⊆ blocked H W Y := ht.1.trans (filter_subset ..)
  have he : Y = {u} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hu)
    intro v hv
    apply mem_singleton.mpr
    by_contra hn
    exact (mem_filter.mp (hf (mem_erase.mpr ⟨hn,hs hv⟩))).2 (by rwa [insert_eq_of_mem hv])
  have hl : Legal H (W.erase u) :=
    legal_sub ht.2 fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_union_right _ hv⟩
  have hi (A : Finset V) (ha : A ∈ trim H) : u ∈ A := by
    by_contra hn
    exact hl _ (trim_subset H ha) fun v hv => mem_erase.mpr
      ⟨fun h => hn (h ▸ hv),(hb _ (trim_subset H ha)).2 hv⟩
  have hj (A : Finset V) (ha : A ∈ trim H) : ∃ v ∈ A, v ≠ u := by
    rw [he] at hy
    by_contra! hn
    exact hy A (trim_subset H ha) fun v hv => mem_singleton.mpr (hn v hv)
  have hp (v : V) (hv : v ∈ W.erase u) : ({v,u} : Finset V) ∈ trim H := by
    have hx := (mem_filter.mp (hf hv)).2
    rw [he] at hx
    obtain ⟨A,ha,hc⟩ := contains_edge hx
    obtain ⟨w,hw,hn⟩ := hj A ha
    have hw' : w = v := (mem_insert.mp (hc hw)).resolve_right (mt mem_singleton.mp hn)
    subst w
    rwa [←Subset.antisymm hc (insert_subset hw (singleton_subset_iff.mpr (hi A ha)))]
  refine Subset.antisymm ?_ ?_
  · intro A ha
    obtain ⟨v,hv,hn⟩ := hj A ha
    have hs' : v ∈ W.erase u := mem_erase.mpr ⟨hn,(hb _ (trim_subset H ha)).2 hv⟩
    exact mem_image.mpr ⟨v,hs',trim_antichain H A ha _ (hp v hs')
      (insert_subset hv (singleton_subset_iff.mpr (hi A ha)))⟩
  intro A ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact hp v hv

end
end Flagship.Containers.Routing.Persistence
