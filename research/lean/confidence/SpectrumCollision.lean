import SpectrumTwo
import SpectrumCores

/-!
# Collision bounds for nearly unit-price covers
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

theorem pair_cost (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Hits G (outside H B)) (hd : Hits K (outside H D)) :
    T ≤ Fragments.price w G + Fragments.price w K + mass w (B ∩ D) +
      mass w (B \ D) * mass w (D \ B) := by
  obtain ⟨A,ha,hn,hp⟩ := two_cover hw B D
  have hh : Hits (G ∪ K ∪ A) H := by
    constructor
    · intro E he
      by_cases h : Disjoint E B
      · obtain ⟨F,hf,hf'⟩ := hb.1 E (mem_filter.mpr ⟨he,h⟩)
        exact ⟨F,mem_union_left _ (mem_union_left _ hf),hf'⟩
      by_cases h' : Disjoint E D
      · obtain ⟨F,hf,hf'⟩ := hd.1 E (mem_filter.mpr ⟨he,h'⟩)
        exact ⟨F,mem_union_left _ (mem_union_right _ hf),hf'⟩
      obtain ⟨F,hf,hf'⟩ := hp E (not_disjoint_iff.mp h) (not_disjoint_iff.mp h')
      exact ⟨F,mem_union_right _ hf,hf'⟩
    intro F hf
    rcases mem_union.mp hf with h|h
    · exact (mem_union.mp h).elim (hb.2 _) (hd.2 _)
    exact hn F h
  linarith only [hc _ hh,union_bill hw (G ∪ K) A,union_bill hw G K,ha]

theorem collision (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hδ : δ ≤ 1/256) (hl : 1-δ ≤ T) (hu : T ≤ 1+δ)
    (hb : Near H W w T δ B) (hd : Near H W w T δ D)
    (hs : 1/4 ≤ mass w (B \ D)) : mass w (B ∩ D) ≤ 80*δ := by
  obtain ⟨_,_,h₁,G,hg,hg'⟩ := hb
  obtain ⟨_,_,h₂,K,hk,hk'⟩ := hd
  change mass w B ≤ _ at h₁
  change mass w D ≤ _ at h₂
  have h₃ := mass_split D B w
  rw [inter_comm] at h₃
  have hx : mass w (B \ D) ≤ 1+2*δ-mass w (B ∩ D) := by linarith [mass_split B D w]
  have hy : mass w (D \ B) ≤ 1+2*δ-mass w (B ∩ D) := by linarith
  have hp := mul_le_mul hx hy (mass_nn hw _) ((mass_nn hw _).trans hx)
  have hz := mass_nn hw (B ∩ D)
  have h₀ : 0 ≤ δ := by linarith
  have ht : 1/8 ≤ 1 - mass w (B ∩ D) := by linarith
  linarith only [pair_cost hw hc hg hk,hl,hg',hk',hp,mul_le_mul_of_nonneg_right ht hz,
    mul_nonneg h₀ hz,mul_le_mul_of_nonneg_left hδ h₀,h₀]

end
end Flagship.Containers.Routing.Precision.Spectrum
