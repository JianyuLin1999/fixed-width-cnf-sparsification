import SplitTallFlow

/-!
# Summing a charge over a single opposite class
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {t s x y p q z d T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

theorem tallFlow_row (hv : v₀ ∈ large W f J)
    (hq : ∀ u ∈ largeOpp W f J (omissions f J v₀),
      largeOpp W f J (omissions f J v₀) = bloc W f J (omissions f J u)) :
    ∑ u ∈ large W f J, tallFlow W w f J v₀ u =
      w v₀ * mass w (largeOpp W f J (omissions f J v₀)) *
        imbalance (mass w (bloc W f J (omissions f J v₀)))
          (mass w (largeOpp W f J (omissions f J v₀))) := by
  have hv' := (mem_filter.mp (mem_filter.mp hv).1).2
  have he := inter_subset_left (s₁ := large W f J) (s₂ := pool W f J (omissions f J v₀))
  rw [←sum_subset he]
  · change (∑ u ∈ largeOpp W f J (omissions f J v₀), _) = _
    rw [show w v₀ * mass w (largeOpp W f J (omissions f J v₀)) =
      ∑ u ∈ largeOpp W f J (omissions f J v₀), w v₀ * w u by rw [mass,mul_sum],sum_mul]
    refine sum_congr rfl fun u hu => ?_
    have hd := (hv'.neighbor (mem_inter.mp hu).2).2
    rw [tallFlow,if_pos hd,hq u hu]
  intro u hu hn
  have hw := (mem_filter.mp (mem_filter.mp hu).1).1
  have hu' := (mem_filter.mp (mem_filter.mp hu).1).2
  refine if_neg fun hd => ?_
  exact hn (mem_inter.mpr ⟨hu,hv'.in_pool hu' hd (mem_filter.mpr ⟨hw,rfl⟩)⟩)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
