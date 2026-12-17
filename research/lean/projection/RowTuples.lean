import CutProduct

/-!
# The product of r dual-row tests
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {d r : ℕ} {u : ℝ}

abbrev Address (r d : ℕ) := Fin r → Flagship.Dual.Row d
def compatible (x y : Address r d) := ∀ i, Flagship.Dual.compatible (x i) (y i)
def product (x y : Address r d) := ∏ i, dual (x i) (y i)

theorem product_value (x y : Address r d) :
    product x y = if compatible x y then (4:ℝ)^r else 0 := by
  by_cases h : compatible x y
  · rw [if_pos h,product]
    simp [dual,h _]
  rw [if_neg h,product]
  unfold compatible at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [dual,hi])

theorem product_bound (x y : Address r d) : |product x y| ≤ (4:ℝ)^r := by
  rw [product_value]
  split
  · exact le_of_eq (abs_of_nonneg (by positivity))
  rw [abs_zero]
  positivity

theorem compatible_symm {x y : Address r d} (h : compatible x y) : compatible y x :=
  fun i => Flagship.Dual.comp_symm (h i)

theorem product_mixed (hu : 0 ≤ u) (hd : 9 ≤ u^2*Flagship.Dual.size d) (r : ℕ) :
    Mixed (product (d:=d) (r:=r)) (8^r*u) := by
  induction r with
  | zero =>
    intro f g _ _
    simp only [bilinear,product,Finset.univ_eq_empty,prod_empty,
      sub_self,mul_zero,sum_const_zero,abs_zero]
    positivity
  | succ r ih =>
    have ht := (dual_mixed hu hd).product ih (product_bound (d:=d) (r:=r))
    let e : (Flagship.Dual.Row d × Address r d) ≃ Address (r+1) d :=
      Fin.consEquiv (fun _ => Flagship.Dual.Row d)
    have he : ∀ x y, product (e x) (e y) = tensor dual product x y := by
      intro x y
      rw [product,Fin.prod_univ_succ,tensor]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      rfl
    intro f g hf hg
    apply (ht.equiv e he f g hf hg).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₀ : (4:ℝ)^r ≤ 8^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h₀ hu,
      mul_nonneg (show 0 ≤ (8:ℝ)^r by positivity) hu]

end
end Robust.Mixing
