import SpectrumMass

/-!
# Exclusive links and products of disjoint vertex classes
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem link_touch (hd : Pure H W w T D) (hv : v₀ ∉ D) (he : E ∈ branch H B v₀) :
    ∃ u ∈ E, u ∈ D \ B := by
  obtain ⟨G,hg,rfl⟩ := mem_image.mp he
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  obtain ⟨u,hu,hu'⟩ := touches.mp hd.2.2 G hg
  have hn : u ≠ v₀ := fun eq => hv (eq ▸ hu')
  refine ⟨u,mem_erase.mpr ⟨hn,hu⟩,mem_sdiff.mpr ⟨hu',?_⟩⟩
  intro h
  exact hn (mem_singleton.mp (hg' ▸ (mem_inter.mpr ⟨hu,h⟩ : u ∈ G ∩ B)))

theorem link_rank (hr : ranked H W (r+1)) (he : E ∈ branch H B v₀) : E.card ≤ r := by
  obtain ⟨G,hg,rfl⟩ := mem_image.mp he
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  have hv : v₀ ∈ G := (mem_inter.mp
    (show v₀ ∈ G ∩ B by rw [hg']; exact mem_singleton_self _)).1
  rw [card_erase_of_mem hv]
  have := (hr G hg).2.2
  omega

def rectangle (S F : Finset V) : Graph V :=
  S.biUnion fun v => (singles F).image (insert v)

theorem rectangle_pay (hw : ∀ v, 0 < w v) (hd : Disjoint S F) :
    Fragments.price w (rectangle S F) ≤ mass w S * mass w F := by
  refine (union_cost hw S (fun v => (singles F).image (insert v))).trans ?_
  unfold mass
  rw [sum_mul,←sites_price F]
  refine sum_le_sum fun v hv => ?_
  unfold Fragments.price
  refine (sum_image_le_of_nonneg (fun _ _ => prod_nonneg (fun u _ => (hw u).le))).trans ?_
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun E he => prod_insert ?_)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  exact fun h => disjoint_left.mp hd hv (mem_singleton.mp h ▸ hu)

theorem rectangle_nonempty (he : E ∈ rectangle S F) : E.Nonempty := by
  obtain ⟨v,_,h⟩ := mem_biUnion.mp he
  obtain ⟨D,_,rfl⟩ := mem_image.mp h
  exact insert_nonempty _ _

theorem rectangle_hits {u v : V} (hu : u ∈ S) (hv : v ∈ F) (hu' : u ∈ E)
    (hv' : v ∈ E) : ∃ D ∈ rectangle S F, D ⊆ E :=
  ⟨{u,v},mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ (mem_image_of_mem _ hv)⟩,
    insert_subset hu' (singleton_subset_iff.mpr hv')⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
