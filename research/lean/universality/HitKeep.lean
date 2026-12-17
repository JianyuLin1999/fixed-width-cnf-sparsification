import HitRestriction

/-!
# Uncovered vertices and intact witnesses after a deletion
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

variable {σ : Fin m ↪ Fin n} {i₀ : Fin m}

def intact (Δ : ℕ) (B : Host n) (R : Finset (Host n)) (U : Finset (Fin n)) :=
  (unhit Δ B).filter (fun v => Disjoint (first Δ R v) U)

def oldUnhit (Δ : ℕ) (σ : Fin m ↪ Fin n) (G : Host n) :=
  (unhit Δ (inside σ G)).map σ

theorem intact_keep (hr : Run (pairs n) R) (he : univ.map σ = univ \ U) :
    intact Δ B R U ⊆ oldUnhit Δ σ B := by
  intro v hv
  obtain ⟨hb,hd⟩ := mem_filter.mp hv
  have hu : v ∈ univ.map σ := by
    rw [he]
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd (first_spec hr v Δ).1⟩
  obtain ⟨i,_,rfl⟩ := mem_map.mp hu
  refine mem_map.mpr ⟨i,unhit_iff.mpr ?_,rfl⟩
  rintro ⟨T,ht,hv⟩
  exact unhit_iff.mp hb ⟨_,clique_inside.mp ht,mem_map.mpr ⟨i,hv,rfl⟩⟩

theorem intact_gone (hr : Run (pairs n) R) (he : univ.map σ = univ \ U)
    (hg : G ∈ R) (hc : isolatedCount Δ G ≤ 0) :
    Disjoint (intact Δ B R U) (oldUnhit Δ σ G) := by
  rw [disjoint_left]
  intro v hv hm
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hm
  obtain ⟨_,hd⟩ := mem_filter.mp hv
  have hs : first Δ R (σ i) ⊆ univ.map σ := by
    rw [he]
    exact fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hx⟩
  obtain ⟨T,_,ht⟩ := subset_map_iff.mp hs
  have hh : σ i ∉ unhit Δ G := fun h => not_lt_of_ge hc (card_pos.mpr ⟨_,h⟩)
  refine unhit_iff.mp hi ⟨T,clique_inside.mpr ?_,?_⟩
  · rw [←ht]; exact (first_spec hr (σ i) Δ).2.2 G hg hh
  exact (mem_map' σ).mp (by rw [←ht];exact (first_spec hr (σ i) Δ).1)

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
