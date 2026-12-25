import SpectrumCount

/-!
# A common unit forced by a point left free in several graph states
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

theorem graph_link (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hb : Pure H W w T B) (hv : v₀ ∈ B)
    (hd : Pure H W w T D) (hd' : v₀ ∉ D)
    (ha : ∀ u ∈ W, u ∉ B → (∀ F, Pure H W w T F → v₀ ∉ F → u ∈ F) → u ∈ S) :
    1 ≤ ∑ u ∈ S, w u := by
  have hh : Hits (singles S) (branch H B v₀) := by
    refine touches.mpr ?_
    intro G hg
    obtain ⟨E,he,rfl⟩ := mem_image.mp hg
    obtain ⟨he,he'⟩ := mem_filter.mp he
    have hy : v₀ ∈ E := (mem_inter.mp
      (show v₀ ∈ E ∩ B from he'.symm ▸ mem_singleton_self _)).1
    have ho : (E.erase v₀).card ≤ 1 := by
      rw [card_erase_of_mem hy]
      have := (hr E he).2.2
      omega
    obtain ⟨u,hu,hu'⟩ := touches.mp hd.2.2 E he
    have hne : u ≠ v₀ := fun eq => hd' (eq ▸ hu')
    have hm := mem_erase.mpr ⟨hne,hu⟩
    refine ⟨u,hm,ha u ((hr E he).2.1 hu) ?_ ?_⟩
    · intro h
      exact hne (mem_singleton.mp (he' ▸ (mem_inter.mpr ⟨hu,h⟩ : u ∈ E ∩ B)))
    intro F hf hv'
    obtain ⟨j,hj,hj'⟩ := touches.mp hf.2.2 E he
    have hej := card_le_one_iff.mp ho hm
      (mem_erase.mpr ⟨fun eq => hv' (eq ▸ hj'),hj⟩)
    rwa [hej]
  simpa only [sites_price] using hb.link hc hw hv _ hh

theorem disjoint_charge (hw : ∀ v, 0 < w v)
    (h : Disjoint S F) (hs : S ⊆ B) (hf : F ⊆ B) :
    (∑ v ∈ S, w v) + (∑ v ∈ F, w v) ≤ ∑ v ∈ B, w v := by
  rw [←sum_union h]
  exact sum_le_sum_of_subset_of_nonneg (union_subset hs hf) (fun v _ _ => (hw v).le)

end
end Flagship.Containers.Routing.Precision.Spectrum
