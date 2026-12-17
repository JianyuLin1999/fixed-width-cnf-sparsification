import TwinLayer

/-!
# Deleting all uncovered vertices and padding by isolated vertices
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

open Twins

theorem covered_inside (he : univ.map σ = univ \ unhit Δ G) :
    isolatedCount Δ (inside σ G) ≤ 0 := by
  rw [isolatedCount,nonpos_iff_eq_zero,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hv : σ i ∉ unhit Δ G := by
    have ht : σ i ∈ univ.map σ := mem_map_of_mem _ (mem_univ i)
    exact (mem_sdiff.mp (he ▸ ht)).2
  rw [unhit_iff,not_not] at hv
  obtain ⟨E,hE,hx⟩ := hv
  have hs : E ⊆ univ.map σ := by
    rw [he]
    exact fun v hv => mem_sdiff.mpr ⟨mem_univ v,fun hh => (unhit_iff.mp hh) ⟨E,hE,hv⟩⟩
  obtain ⟨F,_,rfl⟩ := subset_map_iff.mp hs
  exact unhit_iff.mp hi ⟨F,clique_inside.mpr hE,(mem_map' σ).mp hx⟩

theorem degree_map (σ : Fin m ↪ Fin n) (hj : Deg J Δ) : Deg (J.image (Finset.map σ)) Δ := by
  intro v
  rw [filter_image]
  apply card_image_le.trans
  by_cases h : ∃ i, σ i = v
  · obtain ⟨i,rfl⟩ := h
    simp_rw [mem_map' σ]
    exact hj i
  have hv (E : Finset (Fin m)) : v ∉ E.map σ := by
    intro he
    obtain ⟨i,_,he⟩ := mem_map.mp he
    exact h ⟨i,he⟩
  simp [hv]

theorem on_smaller (h : UniversalOn G m Δ) (hk : k ≤ m) : UniversalOn G k Δ := by
  intro J hj hd
  let τ := Fin.castLEEmb hk
  obtain ⟨π,hπ⟩ := h _ ((image_mono (Finset.map τ) hj).trans (respects τ)) (degree_map τ hd)
  refine ⟨τ.trans π,?_⟩
  rw [image_image] at hπ
  simpa only [comp_def,Finset.map_map] using hπ

theorem on_more (h : UniversalOn G m Δ) (hs : G ⊆ H) : UniversalOn H m Δ :=
  fun J hj hd => (h J hj hd).imp fun _ e => e.trans hs

theorem on_inside (h : AllDegree (inside σ G) Δ) : UniversalOn G m Δ := by
  intro J hj hd
  obtain ⟨π,hπ⟩ := on_self h J hj hd
  refine ⟨π.trans σ,?_⟩
  intro E he
  obtain ⟨F,hf,rfl⟩ := mem_image.mp he
  rw [←Finset.map_map]
  exact (mem_filter.mp (hπ (mem_image_of_mem _ hf))).2

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
