import RateDesignLoads

/-!
# Expressing the ordered edge mass by increasing indices
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

def up (W : ℝ) (A B : Finset (Site n m)) :=
  ∑ x, ∑ y, if arc x y then siteWeight W A x * siteWeight W B y else 0

theorem pair_indicator (x y : Site n m) (a b : ℝ) :
    (if {x,y} ∈ network n m then a*b else 0) =
      (if arc x y then a*b else 0) + (if arc y x then b*a else 0) := by
  by_cases h : arc x y
  · have hn : ¬arc y x := fun h' => (not_lt_of_ge h.1.le) h'.1
    simp [edge_iff,h,hn]
  simp [edge_iff,h,mul_comm]

theorem total_up (W : ℝ) (A B : Finset (Site n m)) :
    links (network n m) (mass n m W) A B = up W A B + up W B A := by
  let f (x y : Site n m) :=
    if {x,y} ∈ network n m then siteWeight W A x * siteWeight W B y else (0 : ℝ)
  have h : (∑ x ∈ A, ∑ y ∈ B, f x y) = ∑ x, ∑ y, f x y := by
    calc
      _ = ∑ x ∈ A, ∑ y, f x y := by
        refine sum_congr rfl fun x _ => sum_subset (subset_univ _) ?_
        intro y _ hy
        simp [f,siteWeight,hy]
      _ = _ := by
        refine sum_subset (subset_univ _) ?_
        intro x _ hx
        simp [f,siteWeight,hx]
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, f x y := by
      simp only [links,crossCost,deg,adj,sum_filter,Finset.mul_sum,mul_ite,mul_zero]
      exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [f,siteWeight,hx,hy]
    _ = _ := by
      rw [h]
      simp only [f,pair_indicator,sum_add_distrib,up]
      exact congrArg _ (sum_comm)

def later (W : ℝ) (B : Finset (Site n m)) (i j : Fin n) :=
  if i < j then load W B j else 0

theorem later_bound (hm : 0 < m) (hw : 0 ≤ W) (B : Finset (Site n m)) (i j : Fin n) :
    |later W B i j| ≤ W / n := by
  unfold later
  split
  · exact load_bound hm hw B j
  rw [abs_zero]; positivity

theorem up_eq (W : ℝ) (A B : Finset (Site n m)) :
    up W A B = ∑ i, ∑ x : Word n m, siteWeight W A (i,x) *
      ∑ j, later W B i j * (if (x j).val = 0 then 1 else 0) := by
  rw [up,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : i < j <;> by_cases hx : (x j).val = 0 <;>
    simp [arc,hi,hx,later,load,Finset.mul_sum]

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
