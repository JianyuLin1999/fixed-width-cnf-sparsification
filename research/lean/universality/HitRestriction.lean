import HitWitness

/-!
# Restriction to a surviving population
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

def inside (σ : Fin m ↪ Fin n) := OrderLaw.project (pairs m) (Finset.map σ)
def subrun (σ : Fin m ↪ Fin n) := projPath (pairs m) (Finset.map σ)

theorem respects (σ : Fin m ↪ Fin n) :
    (pairs m).image (Finset.map σ) ⊆ pairs n := by
  intro E he
  obtain ⟨S,hs,rfl⟩ := mem_image.mp he
  exact mem_powersetCard.mpr ⟨subset_univ _,(card_map ..).trans (mem_powersetCard.mp hs).2⟩

theorem inside_mono (σ : Fin m ↪ Fin n) (hb : B ⊆ G) : inside σ B ⊆ inside σ G :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,hb (mem_filter.mp he).2⟩

theorem extend_inside (he : univ.map σ = univ \ U) (ha : available (inside σ G) d ∅) :
    available G d U := by
  obtain ⟨M,⟨hr,hp⟩,hm⟩ := push_factor σ he ha
  refine ⟨M,⟨hr,hp.trans ?_⟩,hm⟩
  intro E hx
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hs).2

theorem clique_inside {T' : Finset (Fin m)} :
    T' ∈ cliques (inside σ G) d ↔ T'.map σ ∈ cliques G d := by
  simp only [cliques,mem_filter,mem_powersetCard,subset_univ,true_and,card_map]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro S hs
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hs
    obtain ⟨E,hE,rfl⟩ := subset_map_iff.mp h₁
    rw [card_map] at h₂
    exact (mem_filter.mp (h (mem_powersetCard.mpr ⟨hE,h₂⟩))).2
  rintro ⟨hc,h⟩
  refine ⟨hc,?_⟩
  intro E he
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h₂⟩,
    h (mem_powersetCard.mpr ⟨map_subset_map.mpr h₁,by rw [card_map,h₂]⟩)⟩

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
