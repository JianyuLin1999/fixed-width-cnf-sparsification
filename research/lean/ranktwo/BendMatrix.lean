import BendPaths
import BendPerron

/-!
# The weighted adjacency matrix and its second and third powers
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

open Matrix

def adjacency (H : Graph V) (W : Finset V) (w : V → ℝ) : Matrix W W ℝ :=
  Matrix.of fun i j => if ({i.val,j.val}:Finset V) ∈ H then √(w i)*√(w j) else 0

theorem symmetric (H : Graph V) (W : Finset V) (w : V → ℝ) :
    (adjacency H W w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [adjacency,of_apply,star_trivial]
  rw [pair_comm j.val i.val,mul_comm]

theorem row (H : Graph V) (W : Finset V) (w F : V → ℝ) (i : W) :
    (∑ j : W, adjacency H W w i j * F j) =
    ∑ j ∈ adj H W i, (√(w i)*√(w j)) * F j := by
  simp only [adjacency,of_apply,adj,sum_filter,ite_mul,zero_mul]
  exact Finset.sum_coe_sort W
    (fun j => if ({i.val,j}:Finset V) ∈ H then √(w i) * √(w j) * F j else 0)

theorem common_flip (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :
    common H W w i j = common H W w j i := by
  simp only [common,adj,sum_filter]
  exact sum_congr rfl fun _ _ => by split_ifs <;> rfl

theorem path_two (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i j : W) :
    (adjacency H W w ^ 2) i j = √(w i)*√(w j)*common H W w i j := by
  rw [sq,Matrix.mul_apply]
  have h (x : W) : adjacency H W w x j =
      if ({j.val,x.val} : Finset V) ∈ H then √(w j)*√(w x) else 0 := by
    simp only [adjacency,of_apply]
    rw [pair_comm,mul_comm]
  simp_rw [h]
  rw [row H W w (fun x => if ({j.val,x} : Finset V) ∈ H then √(w j)*√(w x) else 0) i,
    common,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  split
  · rw [show √(w i)*√(w x)*(√(w j)*√(w x))=√(w i)*√(w j)*(√(w x))^2 by ring,
      sq_sqrt (hw x).le]
  simp

theorem path_three (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i j : W) :
    (adjacency H W w ^ 3) i j = √(w i)*√(w j)*closed H W w i j := by
  rw [pow_succ',Matrix.mul_apply]
  simp_rw [path_two hw H W,common_flip H W w _ j.val]
  rw [row H W w (fun x => √(w x)*√(w j)*common H W w j x) i,closed,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [common,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split
  · rw [show √(w i)*√(w x)*(√(w x)*√(w j)*w y) =
        √(w i)*√(w j)*((√(w x))^2*w y) by ring,sq_sqrt (hw x).le]
  simp

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
