import OmitCut
import OmitHigh

/-!
# The signed degree deficit across a cut of the varying vertices
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

def omissionDeficit (w : V → ℝ) (f : I → Finset V) (J : Finset I) (v : V) :=
  w v * (1 - 2 * freq f J v)

theorem cut_transfer (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i))
    (hj : 0 < (J.card:ℝ)) (ha : A ⊆ living W f J) :
    (∑ u ∈ A, omissionDeficit w f J u * (2 - deg H (living W f J) w u)) ≤
      ∑ v ∈ living W f J \ A, w v * (2 * freq f J v * min 1 (deg H A w v)
        - deg H A (omissionDeficit w f J) v) := by
  let B := living W f J \ A
  let r := omissionDeficit w f J
  have he : (∑ u ∈ A, r u * (2 - deg H (living W f J) w u)) =
      (∑ u ∈ A, r u * (2 - deg H A w u)) - crossCost H B A w r := by
    rw [cross_symm,crossCost,←sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [degree_split ha]
    unfold B
    ring
  have hb : (∑ v ∈ B, w v * (2 * freq f J v * min 1 (deg H A w v) - deg H A r v)) =
      2 * (∑ v ∈ B, freq f J v * (w v * min 1 (deg H A w v))) - crossCost H B A w r := by
    rw [mul_sum,crossCost,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,hb]
  exact sub_le_sub_right (cut_balance hw hr hc ho hj ha) _

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
