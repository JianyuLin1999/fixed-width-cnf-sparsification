import SpectrumOffer

/-!
# Deficits and surviving intersections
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

def saving (w : V → ℝ) (S : Finset V) := max 0 (1 - mass w S)

omit [DecidableEq V] in
theorem saving_nonneg (w : V → ℝ) (S : Finset V) : 0 ≤ saving w S :=
  le_max_left _ _

theorem residual_strike (hd : Strike E D) (ha : ¬ Strike E (B ∩ D)) :
    Strike (E \ B) (D \ B) := by
  obtain ⟨u,hu,hu'⟩ := hd
  have h : u ∉ B := fun hv => ha ⟨u,hu,mem_inter.mpr ⟨hv,hu'⟩⟩
  exact ⟨u,mem_sdiff.mpr ⟨hu,h⟩,mem_sdiff.mpr ⟨hu',h⟩⟩

theorem skipped (ha : ¬ Strike E (B ∩ D)) (hb : ¬ Strike E ((B \ D) ∩ F)) :
    ¬ Strike E (B ∩ F) := by
  rintro ⟨v,hv,hv'⟩
  obtain ⟨h,h'⟩ := mem_inter.mp hv'
  exact hb ⟨v,hv,mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,fun hd =>
    ha ⟨v,hv,mem_inter.mpr ⟨h,hd⟩⟩⟩,h'⟩⟩

theorem leftover (hb : Strike E B) (ha : ¬ Strike E (B ∩ D)) :
    Strike E (B \ D) := by
  obtain ⟨v,hv,hv'⟩ := hb
  exact ⟨v,hv,mem_sdiff.mpr ⟨hv',fun h => ha ⟨v,hv,mem_inter.mpr ⟨hv',h⟩⟩⟩⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
