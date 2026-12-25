import SpectrumSeed

/-!
# Separation forced by a hit in the next prefix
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

theorem pays (hg : Covers G H) (hd : ∀ F ∈ G, Disjoint F Y)
    (hv : v₀ ∈ Y) (hsub : S ⊆ B) :
    Hits (G \ singles S) (branch H B v₀) := by
  refine ⟨?_,fun F hf => (hg.2 F (mem_sdiff.mp hf).1).1⟩
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨h,h'⟩ := mem_filter.mp he
  obtain ⟨D,hD,hs⟩ := hg.1 E h
  have hn : v₀ ∉ D := fun h => disjoint_left.mp (hd _ hD) h hv
  refine ⟨D,mem_sdiff.mpr ⟨hD,?_⟩,fun v h =>
    mem_erase.mpr ⟨fun eq => hn (eq ▸ h),hs h⟩⟩
  intro hu
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hu
  have h₁ := mem_inter.mpr ⟨hs (mem_singleton_self v),hsub hv'⟩
  rw [h'] at h₁
  exact hn (mem_singleton.mpr (mem_singleton.mp h₁).symm)

theorem split_sum (B D : Finset V) (w : V → ℝ) :
    (∑ v ∈ B \ D, w v) + (∑ v ∈ B ∩ D, w v) = ∑ v ∈ B, w v := by
  have he : B \ D = B \ (B ∩ D) := by ext; simp
  rw [he]
  exact sum_sdiff inter_subset_left

theorem seed_gap (hx : Seed H W w T δ X B) (hy : Seed H W w T δ Y D)
    (hh : ¬ Disjoint B Y) :
    (1:ℝ)/2 - 2*δ ≤ ∑ v ∈ B \ D, w v ∧ (1:ℝ)/2 - 2*δ ≤ ∑ v ∈ D \ B, w v := by
  obtain ⟨v,hv,hvy⟩ := not_disjoint_iff.mp hh
  obtain ⟨G,hg,hs,hd,hp⟩ := hy.2.2
  have hm : singles (B ∩ D) ⊆ G := by
    intro F hf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    exact hs (mem_image_of_mem _ (mem_inter.mp hu).2)
  have hl := hx.2.1 v hv
  have hu := pays hg hd hvy (show B ∩ D ⊆ B from inter_subset_left)
  have hm' : (∑ v ∈ B ∩ D, w v) ≤ T + δ - 1/2 := by
    linarith [hl _ hu,cost_rest hm w]
  constructor
  · linarith [split_sum B D w,hx.1.2.1]
  · rw [inter_comm] at hm'
    linarith [split_sum D B w,hy.1.2.1]

end
end Flagship.Containers.Routing.Precision.Spectrum
