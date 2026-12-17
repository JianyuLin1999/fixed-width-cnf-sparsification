import PinLimit
import HitCeiling

/-!
# Extend a relabelling of the covered complement by one free site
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}

theorem last_set (m : ℕ) :
    univ.map (Fin.castSuccEmb (n:=m)) = univ \ {Fin.last m} := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => Fin.castSucc_ne_last j (mem_singleton.mp h)⟩
  rw [card_sdiff_of_subset (subset_univ _),card_map,card_singleton,card_univ,card_univ,
    Fintype.card_fin,Fintype.card_fin]
  omega

theorem add_site (he : univ.map σ = univ \ S) (hs : S.Nonempty) :
    ∃ τ : Fin (m+1) ↪ Fin n, Fin.castSuccEmb.trans τ = σ := by
  obtain ⟨v,hv⟩ := hs
  have hn : v ∉ Set.range σ := by
    rintro ⟨i,rfl⟩
    have hh : σ i ∈ univ.map σ := mem_map_of_mem _ (mem_univ i)
    rw [he] at hh
    exact (mem_sdiff.mp hh).2 hv
  let τ : Fin (m+1) ↪ Fin n :=
    ⟨Fin.snoc (α:=fun _ => Fin n) σ v,Fin.snoc_injective_iff.mpr ⟨σ.injective,hn⟩⟩
  refine ⟨τ,?_⟩
  apply Embedding.ext
  intro i
  exact Fin.snoc_castSucc (α:=fun _ => Fin n) v σ i

theorem transport {F : Host m} (hu : AllDegree F Δ)
    (hs : F.image (Finset.map σ) ⊆ G) : UniversalOn G m Δ := by
  intro J hj hd
  obtain ⟨π,hπ⟩ := on_self hu J hj hd
  refine ⟨π.trans σ,?_⟩
  intro E he
  obtain ⟨A,hA,rfl⟩ := mem_image.mp he
  rw [←Finset.map_map]
  exact hs (mem_image_of_mem _ (hπ (mem_image_of_mem _ hA)))

theorem transport_union (he : Fin.castSuccEmb.trans τ = σ) {Q : Host (m+1)}
    (hu : AllDegree ((inside σ G).image (Finset.map Fin.castSuccEmb) ∪ Q) Δ) :
    UniversalOn (G ∪ Q.image (Finset.map τ)) (m+1) Δ := by
  refine transport (σ:=τ) hu ?_
  rw [image_union,image_image]
  refine union_subset_union ?_ Subset.rfl
  intro E hE
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hE
  rw [comp_apply,Finset.map_map,he]
  exact (mem_filter.mp hA).2

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
