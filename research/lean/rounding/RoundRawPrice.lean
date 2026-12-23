import RoundAssemble

/-!
# Bounding the price after merging duplicate projected tests
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem pin_cost (hq : ∀ v, 0 ≤ q v) (X : Finset V) :
    price q (pins X) ≤ ∑ v ∈ X, q v := by
  unfold price pins
  refine (sum_image_le_of_nonneg (fun S _ => product_nn hq S)).trans ?_
  simp [product]

theorem on_image (hq : ∀ v, 0 ≤ q v) (hg : G ⊆ A) (X : Finset V) :
    price q (G.image fun S => S \ X) ≤
      ∑ S ∈ A, product q (S \ X) * if S ∈ G then 1 else 0 := by
  unfold price
  refine (sum_image_le_of_nonneg (fun S _ => product_nn hq S)).trans ?_
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hg]

theorem raw_price (hq : ∀ v, 0 ≤ q v) (hg : G ⊆ A)
    (b : Finset V → ℝ) (H : Graph V) (W X : Finset V) :
    price q (useful H (raw A b W X G)) ≤
      (∑ v ∈ hot A b X, q v) + bill A b q W X G := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ (raw A b W X G))
    fun T _ _ => product_nn hq T).trans ?_
  unfold raw bill
  refine (subadd hq _ _).trans (add_le_add (pin_cost hq _) ((subadd hq _ _).trans
    (add_le_add (on_image hq hg X) ?_)))
  unfold price product
  simp only [sum_filter,mul_ite,mul_one,mul_zero,le_refl]

end
end Flagship.Containers.Routing.Rounding
