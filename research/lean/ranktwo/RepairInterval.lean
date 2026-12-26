import RepairStability

/-!
# Control with a single pair of constants on a closed positive time interval
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def rangeSize (a b : ℝ) := max 2 (max b (2/a))

def rangeStrength (a b : ℝ) := editSlope (rangeSize a b) * (a/2)

theorem range_pos (ha : 0 < a) (b : ℝ) : 0 < rangeStrength a b := by
  have hh : 2 ≤ rangeSize a b := le_max_left _ _
  exact mul_pos (editSlope_pos (by linarith)) (by positivity)

theorem range_lower (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (hc : Costly H w T)
    (ha : 0 < a) (ht : t ∈ Set.Icc a b) :
    rangeStrength a b * rho H w W ≤ slack H W w t T := by
  have hh : 2 ≤ rangeSize a b := le_max_left _ _
  have hp : 0 < rangeSize a b := by linarith
  have hlo : 1/rangeSize a b ≤ a/2 := by
    have hu : 2/a ≤ rangeSize a b := le_max_of_le_right (le_max_right _ _)
    rw [div_le_iff₀ hp]
    linarith only [(div_le_iff₀ ha).mp hu]
  have hh' : a/2 ≤ t := by linarith [ht.1]
  have hv : Regime (rangeSize a b) t :=
    ⟨hh,hlo.trans hh',ht.2.trans (le_max_of_le_right (le_max_left _ _))⟩
  have he := interval_bonus hr hw hc hv hlo hh'
  unfold bonus at he
  unfold slack rangeStrength
  linarith only [he,mul_le_mul_of_nonneg_left ht.1
    (mul_nonneg (editSlope_pos hp).le (rho_nn hw H W))]

theorem interval (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (hh : Hits G H)
    (hc : Costly H w (Fragments.price w G)) (ha : 0 < a) (ht : t ∈ Set.Icc a b) :
    rangeStrength a b * rho H w W ≤ slack H W w t (Fragments.price w G) ∧
    slack H W w t (Fragments.price w G) ≤ upperRate b * rho H w W := by
  have hp := ha.trans_le ht.1
  have hu : upperRate t ≤ upperRate b := by
    unfold upperRate
    nlinarith [ht.2]
  refine ⟨range_lower hr hw hc ha ht,?_⟩
  unfold slack
  linarith only [upper hr hw hp hh,mul_le_mul_of_nonneg_right hu (rho_nn hw H W)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
