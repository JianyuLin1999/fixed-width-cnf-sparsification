import PivotLarge

/-!
# Every clique of order one more than the degree bound is a component
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


theorem clique_star (hd : Deg H Δ) (hc : S ∈ cliques H (Δ+1)) (hv : v ∈ S) :
    H.filter (fun E => v ∈ E) =
      (S.erase v).image (fun y => ({v,y} : Finset _)) := by
  obtain ⟨hS,hh⟩ := mem_filter.mp hc
  have hs := (mem_powersetCard.mp hS).2
  symm
  apply eq_of_subset_of_card_le
  · intro E he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨hh (mem_powersetCard.mpr ⟨insert_subset hv
      (singleton_subset_iff.mpr hy),card_pair hn.symm⟩),mem_insert_self ..⟩
  have hi : Set.InjOn (fun y : Fin n => ({v,y} : Finset (Fin n))) ↑(S.erase v) := by
    intro x hx y _ he
    change ({v,x} : Finset _) = {v,y} at he
    have ha : x ∈ ({v,y} : Finset _) := he ▸ mem_insert_of_mem (mem_singleton_self x)
    exact mem_singleton.mp ((mem_insert.mp ha).resolve_left (mem_erase.mp hx).1)
  rw [card_image_of_injOn hi,card_erase_of_mem hv,hs]
  exact hd v

theorem clique_closed (hd : Deg H Δ) (hc : S ∈ cliques H (Δ+1))
    (hv : v ∈ S) (he : E ∈ H) (hx : v ∈ E) : E ⊆ S := by
  have h : E ∈ H.filter (fun E => v ∈ E) := mem_filter.mpr ⟨he,hx⟩
  rw [clique_star hd hc hv] at h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact insert_subset hv (singleton_subset_iff.mpr (mem_erase.mp hy).2)

theorem clique_tiles (hd : Deg H Δ) : Tiles H (Δ+1) (cliques H (Δ+1)) := by
  have hk : ∀ S ∈ cliques H (Δ+1), S.card = Δ+1 :=
    fun S hs => (mem_powersetCard.mp (mem_filter.mp hs).1).2
  refine ⟨⟨hk,?_⟩,?_⟩
  · intro S hs T ht v hv hw
    symm
    apply eq_of_subset_of_card_le _ (le_of_eq ((hk S hs).trans (hk T ht).symm))
    intro x hx
    by_cases he : x = v
    · exact he.symm ▸ hv
    have h : ({v,x} : Finset _) ∈ H := (mem_filter.mp ht).2
      (mem_powersetCard.mpr ⟨insert_subset hw (singleton_subset_iff.mpr hx),card_pair (Ne.symm he)⟩)
    exact clique_closed hd hs hv h (mem_insert_self ..) (by simp)
  intro E he
  obtain ⟨S,hs,h⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hs).2 h

end
end Flagship.Containers.Routing.Universality.Pivot
