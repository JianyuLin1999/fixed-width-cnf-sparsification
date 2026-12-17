import PivotGap

/-!
# Separating off the clique components
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def residue (H : Host n) (d : ℕ) := H \ packed (cliques H d)

theorem residue_sub (H : Host n) (d : ℕ) : residue H d ⊆ H := sdiff_subset

theorem residue_on (hh : H ⊆ pairs n) (hd : Deg H Δ) :
    vertices (residue H (Δ+1)) ⊆ holes (cliques H (Δ+1)) := by
  intro x hx
  obtain ⟨E,he,hx⟩ := mem_biUnion.mp hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hs
  obtain ⟨S,hs,hv⟩ := mem_biUnion.mp hs
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  exact hn (mem_biUnion.mpr ⟨S,hs,mem_powersetCard.mpr
    ⟨clique_closed hd hs hv he hx,(mem_powersetCard.mp (hh he)).2⟩⟩)

theorem deg_subset (hd : Deg H Δ) (hf : F ⊆ H) : Deg F Δ :=
  fun v => (card_le_card (filter_subset_filter _ hf)).trans (hd v)

theorem residue_gap (hh : H ⊆ pairs n) (hd : Deg H Δ) :
    One (residue H (Δ+1)) (rho (Δ+1)) := by
  intro F hf hn
  have h₀ := hf.trans (residue_sub ..)
  have hs := h₀.trans hh
  have h₁ := handshake hs (deg_subset hd h₀)
  have h₂ := complete_size hs
  refine gap_count (Nat.succ_pos _) (vertex_two hn hs) h₂ ?_ h₁
  intro h
  by_contra! he
  have hu : F = powersetCard 2 (vertices F) :=
    eq_of_subset_of_card_le (fun E hE => mem_powersetCard.mpr
      ⟨supported hE,(mem_powersetCard.mp (hs hE)).2⟩)
      (by rw [card_powersetCard];exact he)
  have hc : vertices F ∈ cliques H (Δ+1) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h⟩,hu ▸ h₀⟩
  obtain ⟨E,hE⟩ := hn
  exact (Finset.mem_sdiff.mp (hf hE)).2
    (mem_biUnion.mpr ⟨vertices F,hc,by rw [←hu];exact hE⟩)

end
end Flagship.Containers.Routing.Universality.Pivot
