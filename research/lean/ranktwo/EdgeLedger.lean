import EdgeRemove

/-!
# Decomposing the cost into two terms with nonpositive expectations
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def localGap (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) (C : Finset V) :=
  crossCost H (W \ C) (W \ C) w w -
    ∑ i ∈ C, w i * rate t (deg H (W \ C) w i)

def globalGap (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) (C : Finset V) :=
  crossCost H (W \ C) W w w -
    ∑ i ∈ C, w i * rate (rebate t) (deg H W w i)

theorem mixed_charge (hs : C ⊆ W) (H : Graph V) (w : V → ℝ) (t θ : ℝ) :
    2*(∑ i ∈ C, w i) + crossCost H (W \ C) (W \ C) w w -
      (∑ i ∈ C, w i * demand t θ (deg H (W \ C) w i) (deg H W w i)) =
    (2 + rate t 1)*(∑ i ∈ C, w i) +
      (1-θ)*localGap H W w t C + θ*globalGap H W w t C := by
  have he : crossCost H (W \ C) W w w =
      crossCost H (W \ C) (W \ C) w w + crossCost H C (W \ C) w w := by
    rw [cross_symm H C (W \ C)]
    simp only [crossCost,degree_split hs H w,mul_add,sum_add_distrib]
  have hh : (∑ i ∈ C, w i * demand t θ (deg H (W \ C) w i) (deg H W w i)) =
      (1-θ)*(∑ i ∈ C, w i*rate t (deg H (W \ C) w i)) +
      θ*(∑ i ∈ C, w i*rate (rebate t) (deg H W w i)) -
      θ*crossCost H C (W \ C) w w - rate t 1*(∑ i ∈ C, w i) := by
    simp only [crossCost,Finset.mul_sum,←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold demand; ring
  rw [localGap,globalGap,he,hh]
  ring

theorem cost_bound (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (ht : 0 < t)
    (hv : ∀ i ∈ W, rebate t * deg H W w i ≤ log (t/rebate t)) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, ∀ C ⊆ W,
      2*T ≤ (2 + rate t 1)*(∑ i ∈ C, w i) +
        (1-θ)*localGap H W w t C + θ*globalGap H W w t C := by
  obtain ⟨θ,hθ,h⟩ := scalar ht
  refine ⟨θ,hθ,?_⟩
  intro C hs
  have hq (i : V) (hi : i ∈ C) := h (deg H (W \ C) w i) (deg H W w i)
    (degree_nn hw _ _ _) (by
      rw [degree_split hs H w i]
      exact le_add_of_nonneg_right (degree_nn hw _ _ _)) (hv i (hs hi))
  choose! p hp hle using hq
  rw [←mixed_charge hs H w t θ,le_sub_iff_add_le]
  refine le_trans ?_ (removal hr ho hw hc hs hp)
  exact add_le_add le_rfl (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hle i hi) (hw i).le)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
