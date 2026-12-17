import PivotRemnant

/-!
# Relabelling the remainder without its padding by isolated vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


theorem push_simple (hi : Set.InjOn f W) (hv : vertices F ⊆ W) (hh : F ⊆ pairs n) :
    pushGraph F f ⊆ pairs m := by
  intro B hB
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hB
  refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
  rw [card_image_of_injOn (hi.mono (show (E : Set (Fin n)) ⊆ W from
    (supported hE).trans hv)),(mem_powersetCard.mp (hh hE)).2]

theorem push_deg (hw : W.card = m) (hi : Set.InjOn f W)
    (hv : vertices F ⊆ W) (hd : Deg F Δ) : Deg (pushGraph F f) Δ := by
  obtain ⟨e,_,_,_,he⟩ := inverse_on hw hi
  intro y
  have hs : (pushGraph F f).filter (fun E => y ∈ E) ⊆
      pushGraph (F.filter (fun E => e y ∈ E)) f := by
    intro A ha
    obtain ⟨ha,hY⟩ := mem_filter.mp ha
    obtain ⟨E,hE,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hY
    exact mem_image.mpr ⟨E,mem_filter.mpr ⟨hE,by rw [he _ (hv (supported hE hx))];exact hx⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (hd (e y)))

theorem push_one (hi : Set.InjOn f W) (hv : vertices F ⊆ W) (ho : One F ρ) :
    One (pushGraph F f) ρ := by
  intro J hj hn
  let L := F.filter (fun E => E.image f ∈ J)
  have hs : L ⊆ F := filter_subset ..
  have he : pushGraph L f = J := by
    ext E
    constructor
    · intro he
      obtain ⟨A,ha,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ha).2
    intro he
    obtain ⟨A,ha,rfl⟩ := mem_image.mp (hj he)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ha,he⟩,rfl⟩
  have hl : vertices L ⊆ W := (biUnion_subset_biUnion_of_subset_left id hs).trans hv
  rw [←he,push_card hi hl,push_vertices,card_image_of_injOn
    (hi.mono (show (vertices L : Set (Fin n)) ⊆ W from hl))]
  rw [←he] at hn
  exact ho _ hs (image_nonempty.mp hn)

end
end Flagship.Containers.Routing.Universality.Pivot
