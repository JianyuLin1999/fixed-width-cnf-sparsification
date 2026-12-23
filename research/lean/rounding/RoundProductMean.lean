import RoundProduct

/-!
# Moments of the unobserved coordinates
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem absent_products (hs : S ⊆ W) (p q : V → ℝ) :
    mean W p (fun X => product q (S \ X)) =
      ∏ v ∈ S, (p v + (1-p v)*q v) := by
  let g (v : V) := if v ∈ S then q v else 1
  have hg : ∀ X, (∏ v ∈ W \ X, g v) = product q (S \ X) := by
    intro X
    have he : (W \ X).filter (fun v => v ∈ S) = S \ X := by
      ext v
      by_cases hv : v ∈ S
      · simp [hv,hs hv]
      simp [hv]
    unfold product
    rw [←he,prod_filter]
  have he : (∏ v ∈ W, (p v + (1-p v)*g v)) = ∏ v ∈ S, (p v + (1-p v)*q v) := by
    refine Eq.trans (prod_subset hs ?_).symm ?_
    · intro v _ hv
      simp [g,hv]
    exact prod_congr rfl fun v hv => by simp [g,hv]
  rw [←he,prod_add p (fun v => (1-p v)*g v)]
  unfold mean
  apply sum_congr rfl
  intro X _
  rw [weight,prod_mul_distrib,hg, mul_assoc]

theorem present (hs : S ⊆ W) (p : V → ℝ) :
    mean W p (fun X => if S ⊆ X then 1 else 0) = product p S := by
  convert absent_products hs p (fun _ => 0) using 1
  · apply congrArg (mean W p)
    funext X
    simp [product,zero_pow_eq,sdiff_eq_empty_iff_subset]
  simp [product]

theorem absent (hs : S ⊆ W) (p : V → ℝ) :
    mean W p (fun X => if Disjoint X S then 1 else 0) = ∏ v ∈ S, (1-p v) := by
  let g (v : V) := if v ∈ S then 0 else p v
  have he : ∏ v ∈ W, (g v + (1-p v)) = ∏ v ∈ S, (1-p v) := by
    refine Eq.trans (prod_subset hs ?_).symm ?_
    · intro v _ hv
      simp [g,hv]
    exact prod_congr rfl fun v hv => by simp [g,hv]
  rw [←he,prod_add]
  apply sum_congr rfl
  intro X _
  have h : ∏ v ∈ X, g v = if Disjoint X S then ∏ v ∈ X, p v else 0 := by
    by_cases hx : Disjoint X S
    · rw [if_pos hx]
      exact prod_congr rfl fun v hv => if_neg (disjoint_left.mp hx hv)
    rw [if_neg hx]
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hx
    exact prod_eq_zero hv (if_pos hv')
  rw [weight,h]
  by_cases h' : Disjoint X S <;> simp [h']

end
end Flagship.Containers.Routing.Rounding
