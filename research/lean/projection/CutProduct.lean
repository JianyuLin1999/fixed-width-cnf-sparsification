import WeightedCut

/-!
# A cut estimate for a product of independent relations
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]
  {K : A → A → ℝ} {T : B → B → ℝ} {u v C : ℝ}

def tensor (K : A → A → ℝ) (T : B → B → ℝ) (x y : A × B) := K x.1 y.1 * T x.2 y.2

theorem Mixed.equiv (h : Mixed K u) (e : A ≃ B) (ht : ∀ x y, T (e x) (e y) = K x y) :
    Mixed T u := by
  intro f g hf hg
  have he : size B = size A := by rw [size,size,Fintype.card_congr e]
  rw [he,bilinear,← e.sum_comp]
  simp_rw [← e.sum_comp (fun y => f (e _)*g y*(T (e _) y-1)),ht]
  exact h (f ∘ e) (g ∘ e) (fun _ => hf _) (fun _ => hg _)

theorem sum_cast {ι : Type} [Fintype ι] {w : ι → ι → ℝ} {b : ℝ}
    (h : ∀ x y, |w x y| ≤ b) :
    |∑ x, ∑ y, w x y| ≤ size ι ^ 2 * b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (x) : |∑ y, w x y| ≤ ∑ _y : ι, b :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => h x y)
  refine (sum_le_sum fun x _ => he x).trans ?_
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,size]
  exact le_of_eq (by ring)

theorem Mixed.product (hk : Mixed K u) (ht : Mixed T v)
    (hT : ∀ x y, |T x y| ≤ C) :
    Mixed (tensor K T) (C*u+v) := by
  intro f g hf hg
  let U := fun x y : B => T x y * bilinear (fun i j => K i j-1)
      (fun i => f (i,x)) (fun j => g (j,y))
  let V := fun i j : A => bilinear (fun x y => T x y-1)
      (fun x => f (i,x)) (fun y => g (j,y))
  have h₁ : |∑ x, ∑ y, U x y| ≤ size B ^ 2*(C*(u * size A ^ 2)) := by
    apply sum_cast
    intro x y
    unfold U
    rw [abs_mul]
    exact mul_le_mul (hT _ _) (hk _ _ (fun _ => hf _) (fun _ => hg _))
      (abs_nonneg _) ((abs_nonneg _).trans (hT x y))
  have h₂ : |∑ i, ∑ j, V i j| ≤ size A ^ 2*(v * size B ^ 2) :=
    sum_cast fun _ _ => ht _ _ (fun _ => hf _) (fun _ => hg _)
  have h₃ :
      bilinear (fun x y => tensor K T x y-1) f g = (∑ x, ∑ y, U x y) + ∑ i, ∑ j, V i j := by
    have swap {A B : Type} [Fintype A] [Fintype B] (h : A → B → A → B → ℝ) :
        (∑ i, ∑ x, ∑ j, ∑ y, h i x j y) = ∑ x, ∑ y, ∑ i, ∑ j, h i x j y := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine Eq.trans (b:=∑ j, ∑ y, ∑ i, h i x j y) ?_ ?_
      · exact sum_congr rfl fun j _ => sum_comm
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    simp only [bilinear,tensor,U,V,Fintype.sum_prod_type,mul_sum]
    rw [← swap (fun i x j y => T x y*(f (i,x)*g (j,y)*(K i j-1)))]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun j x => ∑ y, f (i,x)*g (j,y)*(T x y-1))]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h₃,show size (A × B) = size A * size B by simp [size]]
  apply (abs_add_le _ _).trans
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

end
end Robust.Mixing
