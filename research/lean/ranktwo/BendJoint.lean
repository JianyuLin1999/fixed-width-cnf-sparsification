import BendMultiplicity
import BendEdgeSum

/-!
# From triangle and walk counts to joint blocking probabilities
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

theorem joint_lower (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2*K) (ht : 1/K ≤ t) (ht' : t ≤ K) (hK : 1 ≤ K)
    (hi : i ∈ W) (hj : j ∈ W) :
    evidence K * survive H W w t * (common H W w i j + openPaths H W w i j) ≤
      4*mean W w t (both H W i j) := by
  have hk : 0 < K := by linarith
  have hp := le_trans (show 0 ≤ 1/K by positivity) ht
  rw [←witness_sum]
  let F := fun x y => traceOn H (hood H W i j) {x,y}
  have h (X) (_ : X ⊆ W) :
      (∑ x ∈ adj H W i, ∑ y ∈ adj H W j, F x y X) ≤ 4*both H W i j X :=
    multiplicity hr.base _ _ X
  have hs := Profile.monotone hp (fun v _ => (hw v).le) h
  rw [mean_sum (adj H W i) (fun x X => ∑ y ∈ adj H W j, F x y X),Profile.times] at hs
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum ?_) hs
  intro x hx
  rw [mean_sum (adj H W j) (F x),Finset.mul_sum]
  exact sum_le_sum fun y hy => witness_cost hr ho hw hd ht ht' hK hi hj hx hy

theorem both_sum (H : Graph V) (W X : Finset V) (w : V → ℝ) :
    edgeSum H W w (fun i j => both H W i j X) =
      okay H X * crossCost H (blocked H W X) (blocked H W X) w w := by
  let C := blocked H W X
  have ha (i : V) : adj H C i = (adj H W i).filter (· ∈ C) := by
    ext v
    have h : v ∈ C → v ∈ W := fun hv => block_sub _ _ _ hv
    simp only [adj_mem,mem_filter]
    tauto
  change _ = _ * crossCost H C C w w
  unfold crossCost deg
  simp_rw [ha]
  conv_rhs => rw [show C = W.filter (· ∈ C) from by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (block_sub H W X)]]
  simp only [edgeSum,sum_filter,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ C
  · simp only [if_pos hi,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    have hj : j ∈ adj H W i → j ∈ W := fun h => adj_sub _ _ _ h
    by_cases hh : j ∈ C <;> simp [both,C] at hi hh ⊢ <;> simp_all
    ring
  simp only [if_neg hi,mul_zero]
  apply sum_eq_zero
  intro j _
  exact mul_eq_zero_of_right _ (if_neg (fun h => hi h.1))

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
