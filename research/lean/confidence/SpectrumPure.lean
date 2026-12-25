import SpectrumIndex

/-!
# Optimal covers made only of single vertices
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

def Pure (H : Graph V) (W : Finset V) (w : V → ℝ) (T : ℝ) (B : Finset V) :=
  B ⊆ W ∧ (∑ v ∈ B, w v) = T ∧ Hits (singles B) H

theorem touches : Hits (singles B) H ↔ ∀ E ∈ H, ∃ v ∈ E, v ∈ B := by
  constructor
  · intro h E he
    obtain ⟨F,hf,hs⟩ := h.1 E he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact ⟨v,singleton_subset_iff.mp hs,hv⟩
  intro h
  constructor
  · intro E he
    obtain ⟨v,hv,hv'⟩ := h E he
    exact ⟨{v},mem_image_of_mem _ hv',singleton_subset_iff.mpr hv⟩
  intro E he
  obtain ⟨v,_,rfl⟩ := mem_image.mp he
  exact singleton_nonempty v

theorem Pure.covers (hb : Pure H W w T B) (hc : Costly H w T)
    (hw : ∀ v, 0 < w v) : Covers (singles B) H := by
  refine ⟨hb.2.2.1,?_⟩
  intro F hf
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  refine ⟨singleton_nonempty _,?_⟩
  by_contra! hx
  have ha : Hits (singles (B.erase v)) H := by
    refine touches.mpr ?_
    intro E he
    obtain ⟨u,hu,hu'⟩ := touches.mp hb.2.2 E he
    exact ⟨u,hu,mem_erase.mpr ⟨fun eq => hx E he (singleton_subset_iff.mpr (eq ▸ hu)),hu'⟩⟩
  have hl := hc _ ha
  rw [sites_price] at hl
  linarith [hw v,hb.2.1,add_sum_erase B w hv]

theorem Pure.link (hb : Pure H W w T B) (hc : Costly H w T)
    (hw : ∀ v, 0 < w v) (hv : v₀ ∈ B) : Costly (branch H B v₀) w 1 := by
  have hh : Best H B w 0 (singles B) := by
    refine ⟨hb.covers hc hw,?_⟩
    intro G hg
    simpa only [adjusted,zero_mul,sub_zero,sites_price,hb.2.1] using hc G (to_hits hg)
  have he : sites (singles B) B = B := by
    refine Subset.antisymm (sites_in _ _) fun v h => ?_
    exact mem_filter.mpr ⟨h,mem_image_of_mem _ h⟩
  simpa only [he,sub_zero] using link_price hw hh le_rfl (show v₀ ∈ sites (singles B) B by
    rwa [he])

end
end Flagship.Containers.Routing.Precision.Spectrum
