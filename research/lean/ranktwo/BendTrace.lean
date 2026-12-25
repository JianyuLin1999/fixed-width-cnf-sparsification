import BendMatrix

/-!
# Trace identities for weighted closed walks
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

open Matrix

theorem trace_edge (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V)
    (B : Matrix W W ℝ) (F : V → V → ℝ)
    (h : ∀ i j : W, ({i.val,j.val} : Finset V) ∈ H →
      B i j = √(w i)*√(w j)*F i j) :
    (B * adjacency H W w).trace = edgeSum H W w F := by
  have he (i : W) :
      (B * adjacency H W w) i i = ∑ j ∈ adj H W i, w i * w j * F i j := by
    rw [Matrix.mul_apply,adj,sum_filter,←Finset.sum_coe_sort W]
    apply sum_congr rfl
    intro j _
    simp only [adjacency,of_apply]
    rw [pair_comm j.val i.val]
    by_cases hm : ({i.val,j.val} : Finset V) ∈ H
    · rw [if_pos hm,if_pos hm,h i j hm]
      rw [show √(w i)*√(w j)*F i j*(√(w j)*√(w i)) =
          (√(w i))^2*(√(w j))^2*F i j by ring,sq_sqrt (hw _).le,sq_sqrt (hw _).le]
    rw [if_neg hm,if_neg hm,mul_zero]
  rw [Matrix.trace,edgeSum,←Finset.sum_coe_sort W]
  exact sum_congr rfl fun i _ => he i

theorem second (hw : ∀ i, 0 < w i) (hr : ranked H W 2) (ho : Loopless H) :
    (adjacency H W w ^ 2).trace = 2*Fragments.price w H := by
  rw [sq,←edge_total hr ho]
  exact trace_edge hw H W _ _ fun i j h => by simp [adjacency,h]

theorem third (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    (adjacency H W w ^ 3).trace = edgeSum H W w (common H W w) := by
  rw [pow_succ]
  exact trace_edge hw H W _ _ fun i j _ => path_two hw H W i j

theorem fourth (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    (adjacency H W w ^ 4).trace = edgeSum H W w (closed H W w) := by
  rw [pow_succ]
  exact trace_edge hw H W _ _ fun i j _ => path_three hw H W i j

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
