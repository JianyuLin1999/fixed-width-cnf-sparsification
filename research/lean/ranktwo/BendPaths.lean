import EdgeEquality

/-!
# Deficient degrees, common neighbours and three-step paths with a missing edge
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def edgeSum (H : Graph V) (W : Finset V) (w : V → ℝ) (F : V → V → ℝ) :=
  ∑ i ∈ W, ∑ j ∈ adj H W i, w i * w j * F i j

def rowSum (H : Graph V) (W : Finset V) (w : V → ℝ) (F : V → ℝ) :=
  ∑ i ∈ W, w i * deg H W w i * F i

def dev (H : Graph V) (W : Finset V) (w : V → ℝ) :=
  rowSum H W w (fun i => |1-deg H W w i|)

def common (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :=
  ∑ x ∈ adj H W i, if ({j,x} : Finset V) ∈ H then w x else 0

def closed (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :=
  ∑ x ∈ adj H W i, ∑ y ∈ adj H W j, if ({x,y} : Finset V) ∈ H then w x*w y else 0

def openPaths (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :=
  ∑ x ∈ adj H W i, ∑ y ∈ adj H W j, if ({x,y} : Finset V) ∈ H then 0 else w x*w y

theorem path_total (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :
    closed H W w i j + openPaths H W w i j = deg H W w i * deg H W w j := by
  rw [deg,deg,Finset.sum_mul]
  simp only [closed,openPaths,Finset.mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp

theorem edges_symm (H : Graph V) (W : Finset V) (w : V → ℝ) (F : V → V → ℝ) :
    edgeSum H W w F = edgeSum H W w (fun i j => F j i) := by
  simp only [edgeSum,adj,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [pair_comm i j,mul_comm (w i)]

theorem edges_rows (H : Graph V) (W : Finset V) (w : V → ℝ) (F : V → ℝ) :
    edgeSum H W w (fun i _ => F i) = rowSum H W w F := by
  simp only [edgeSum,rowSum,deg,Finset.mul_sum,Finset.sum_mul]

theorem edges_both (H : Graph V) (W : Finset V) (w : V → ℝ) (F : V → ℝ) :
    edgeSum H W w (fun i j => F i + F j) = 2*rowSum H W w F := by
  rw [two_mul,←edges_rows,show edgeSum H W w (fun i j => F i + F j) =
      edgeSum H W w (fun i _ => F i) + edgeSum H W w (fun _ j => F j) by
    simp only [edgeSum,mul_add,sum_add_distrib],edges_symm H W w (fun _ j => F j)]

theorem edge_total (hr : ranked H W 2) (ho : Loopless H) (w : V → ℝ) :
    edgeSum H W w (fun _ _ => 1) = 2*Fragments.price w H := by
  simpa only [edgeSum,crossCost,deg,Finset.mul_sum,mul_one] using cross_total hr ho w

theorem dev_nn (hw : ∀ v, 0 < w v) (H : Graph V) (W : Finset V) :
    0 ≤ dev H W w := sum_nonneg fun i _ =>
  mul_nonneg (mul_nonneg (hw i).le (degree_nn hw _ _ _)) (abs_nonneg _)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
