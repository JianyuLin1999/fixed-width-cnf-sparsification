import PivotOutside

/-!
# The necessary near-factor leaves at most the residue many uncovered vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


theorem missed_le (hu : AllDegree H Δ) : missed Δ H ≤ Δ := by
  obtain ⟨M,hm,hn⟩ := many_rows n (show 0 < Δ+1 by omega)
  obtain ⟨σ,hσ⟩ := hu _ (packed_edges M) (packed_degree hm)
  have hc : ∀ S ∈ M, S.map σ.toEmbedding ∈ cliques H (Δ+1) := by
    intro S hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,hm.1 _ hs]⟩,?_⟩
    intro E he
    obtain ⟨h,hk⟩ := mem_powersetCard.mp he
    obtain ⟨F,hF,rfl⟩ := subset_map_iff.mp h
    rw [card_map] at hk
    exact hσ (mem_image.mpr ⟨F,mem_biUnion.mpr ⟨S,hs,mem_powersetCard.mpr ⟨hF,hk⟩⟩,rfl⟩)
  have hs : (vertices M).map σ.toEmbedding ⊆ vertices (cliques H (Δ+1)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨S,hS,h⟩ := mem_biUnion.mp hx
    exact supported (hc S hS) (mem_map.mpr ⟨x,h,rfl⟩)
  have h := card_le_card hs
  rw [card_map,volume hm] at h
  rw [missed_val,holes,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact_mod_cast (show n - (vertices (cliques H (Δ+1))).card ≤ Δ by omega)

end
end Flagship.Containers.Routing.Universality.Pivot
