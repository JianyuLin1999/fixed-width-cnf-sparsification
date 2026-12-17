import TwinFans

/-!
# A relabelling that leaves all common fan edges fixed
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

namespace Twins
variable {π : Equiv.Perm (Fin n)}

theorem map_same (hπ : ∀ v ∉ U, π v = v) (hE : E ⊆ univ \ U) :
    E.map π.toEmbedding = E := by
  refine eq_of_subset_of_card_le ?_ (by simp)
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
  change π w ∈ E
  rwa [hπ w (mem_sdiff.mp (hE hw)).2]

theorem copy_edge (hπ : S.map π.toEmbedding = T) (hπ' : ∀ v ∉ U, π v = v)
    (hv : v ∈ S) (hF : W ⊆ univ \ U) (he : E ∈ complete (insert v W))
    (X G : Host n) :
    E ∈ X ∪ G \ block S ↔
      E.map π.toEmbedding ∈ X.image (Finset.map π.toEmbedding) ∪ G \ block T := by
  have hb : E.map π.toEmbedding ∈ block T ↔ E ∈ block S := by
    rw [←block_eq hπ]
    simp only [mem_image,(Finset.map_injective π.toEmbedding).eq_iff,exists_eq_right]
  simp only [mem_union,Finset.mem_sdiff,hb,mem_image,
    (Finset.map_injective π.toEmbedding).eq_iff,exists_eq_right]
  by_cases h : E ∈ block S
  · simp [h]
  have h' : v ∉ E := by
    intro hx
    exact h (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩,
      fun hh => disjoint_left.mp hh hx hv⟩)
  have ht : E ⊆ W := by
    intro w hw
    exact (mem_insert.mp ((mem_powersetCard.mp he).1 hw)).resolve_left (fun e => h' (e ▸ hw))
  rw [map_same hπ' (ht.trans hF)]

theorem copy_clique (hπ : S.map π.toEmbedding = T) (hπ' : ∀ v ∉ U, π v = v)
    (hv : v ∈ S) (hF : W ⊆ univ \ U) (X G : Host n) :
    complete (insert v W) ⊆ X ∪ G \ block S ↔
      complete (insert (π v) W) ⊆ X.image (Finset.map π.toEmbedding) ∪ G \ block T := by
  have h : insert (π v) W = (insert v W).map π.toEmbedding := by
    rw [map_insert,map_same hπ' hF]
    rfl
  rw [h]
  constructor
  · intro H E he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    obtain ⟨F,hF',rfl⟩ := subset_map_iff.mp hs
    rw [card_map] at hc
    have hh : F ∈ complete (insert v W) := mem_powersetCard.mpr ⟨hF',hc⟩
    exact (copy_edge hπ hπ' hv hF hh X G).mp (H hh)
  intro H E he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  exact (copy_edge hπ hπ' hv hF he X G).mpr (H (mem_powersetCard.mpr
    ⟨map_subset_map.mpr hs,by rw [card_map,hc]⟩))

end Twins

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
