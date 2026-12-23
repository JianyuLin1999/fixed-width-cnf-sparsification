import PairKernel

/-!
# A supporting line for the log loss of a forbidden pair
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Pair
variable {a b c d t u x y z : ℝ}

theorem tangent (ha : 0 ≤ a) (y : ℝ) :
    ∃ r k : ℝ, 0 ≤ r ∧ 0 ≤ k ∧ r+k*y = F a y ∧ ∀ z : ℝ, F a z ≤ r+k*z := by
  let k := chance a * Real.exp (-y) / Real.exp (-F a y)
  have he : k * Real.exp (-F a y) = chance a * Real.exp (-y) :=
    div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hr : (1-k)*Real.exp (-F a y) = Real.exp (-a) := by
    rw [sub_mul,one_mul,he,law ha]
    ring
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (chance_nn ha) (Real.exp_pos _).le)
    (Real.exp_pos _).le
  have hl : 0 ≤ 1-k := nonneg_of_mul_nonneg_left
    ((Real.exp_pos _).le.trans hr.ge) (Real.exp_pos _)
  have h (z : ℝ) : F a z ≤ (F a y - k*y)+k*z := by
    have hc := convexOn_exp.2 (Set.mem_univ (y-z)) (Set.mem_univ 0) hk hl
      (show k+(1-k)=1 by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hc
    rw [← neg_le_neg_iff,←Real.exp_le_exp,law ha,
      show -((F a y-k*y)+k*z) = k*(y-z) + -F a y by ring,Real.exp_add]
    apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
    rw [add_mul,hr,mul_right_comm,he,mul_assoc,←Real.exp_add,
      show -y + (y-z) = -z by ring,add_comm]
  refine ⟨F a y - k*y,k,?_,hk,by ring,h⟩
  simpa using h 0

theorem support (ha : 0 < a) (y : ℝ) :
    ∃ r k : ℝ, 0 ≤ r ∧ r*a+k*y = F a y ∧
    ∀ x z : ℝ, 0 ≤ x → x ≤ a → 0 ≤ z → F x z ≤ r*x+k*z := by
  obtain ⟨r,k,hr,hk,he,h⟩ := tangent ha.le y
  refine ⟨r/a,k,div_nonneg hr ha.le,by rw [div_mul_cancel₀ _ ha.ne',he],?_⟩
  intro x z hx hu hz
  rcases hx.eq_or_lt with h₀|hx
  · subst x
    simp only [left_zero,mul_zero,zero_add]
    exact mul_nonneg hk hz
  have hp := ray hx.le hz ((one_le_div hx).mpr hu)
  rw [mul_div_cancel₀ _ hx.ne'] at hp
  have ht := hp.trans (h _)
  apply le_of_mul_le_mul_right _ (div_pos ha hx)
  apply ht.trans
  apply le_of_eq
  field_simp

end Pair
end
end Flagship.Containers.Routing
