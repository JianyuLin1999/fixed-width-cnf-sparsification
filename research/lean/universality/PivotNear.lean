import PivotBlock

/-!
# A graph encoding forbidden short distances
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem two_with (he : E.card = 2) (hv : v ∈ E) :
    ∃ y ∈ E, E = {v,y} := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp he
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact ⟨y,by simp,rfl⟩
  exact ⟨x,by simp,pair_comm ..⟩

theorem pair_star (T : Finset (Fin n)) (v : Fin n) :
    ((powersetCard 2 T).filter fun E => v ∈ E).card ≤ T.card := by
  refine le_trans (b:= (T.image (fun y => ({v,y} : Finset _))).card) ?_ card_image_le
  apply card_le_card
  intro E he
  obtain ⟨h,hv⟩ := mem_filter.mp he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
  obtain ⟨y,hy,he⟩ := two_with hc hv
  exact mem_image.mpr ⟨y,hs hy,he.symm⟩

def near (C : Host n) (D : ℕ) : Host n :=
  (pairs n).filter (fun E => ∀ x ∈ E, ∀ y ∈ E, y ∈ reach C x (D+D))

def radius (Δ D : ℕ) := (2*Δ+1)^(D+D)

theorem near_deg (hj : J ⊆ pairs m) (hd : Deg J Δ) (D : ℕ) :
    Deg (near J D) (radius Δ D) := by
  intro v
  refine le_trans (b:= ((reach J v (D+D)).image (fun y => ({v,y} : Finset _))).card)
    ?_ (card_image_le.trans (reach_card hj hd _ _))
  apply card_le_card
  intro E he
  obtain ⟨h,hv⟩ := mem_filter.mp he
  obtain ⟨hs,hc⟩ := mem_filter.mp h
  obtain ⟨y,hy,he⟩ := two_with (mem_powersetCard.mp hs).2 hv
  exact mem_image.mpr ⟨y,hc v hv y hy,he.symm⟩

theorem near_pair {x y : Fin m} (h : x ≠ y) (hy : y ∈ reach J x (D+D)) :
    ({x,y} : Finset _) ∈ near J D := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair h⟩,?_⟩
  intro u hu v hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact self_reach ..
  · exact hy
  · exact reach_rev hy
  exact self_reach ..

end
end Flagship.Containers.Routing.Universality.Pivot
