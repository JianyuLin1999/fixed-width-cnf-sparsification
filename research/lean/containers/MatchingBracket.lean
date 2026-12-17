import GapTest

/-!
# Two values of the density bracketing any odd-rank balance point
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

namespace Board


theorem small_side (hp : 0 < p) (hp' : p < 1) (hk : k*p < 1) (i : ℕ) :
    1-p^i < (1-p^(i+1))^k := by
  have h : p^(i+1) ≤ 1 := pow_le_one₀ hp.le hp'.le
  have ht := one_add_mul_le_pow (by linarith : -2 ≤ -(p^(i+1))) k
  rw [← sub_eq_add_neg] at ht
  refine lt_of_lt_of_le ?_ ht
  rw [pow_succ]
  linarith only [mul_lt_mul_of_pos_right hk (pow_pos hp i)]

theorem product_one (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    (1-p)^k*(1+k*p) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ p) k)
    (pow_nonneg (sub_nonneg.mpr hp') k)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hp') (by positivity)) (by nlinarith)

theorem big_side (hp : 0 < p) (hp' : p < 1/2) (hk : 2 ≤ k*p) (hi : 0 < i) :
    (1-p^(i+1))^k ≤ 1-p^i := by
  have ht : p^i ≤ 1/2 := (pow_le_of_le_one hp.le (by linarith) hi.ne').trans hp'.le
  have hu := product_one (pow_nonneg hp.le (i+1)) (pow_le_one₀ hp.le (by linarith)) k
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+k*p^(i+1))
  refine hu.trans ?_
  have hh : 2*p^i ≤ k*p^(i+1) := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hp.le i)]
  linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-p^i),
    mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le i)]

theorem bracket (hi : 0 < i) (hb : 0 < b) (hb' : b < 1/2) :
    ∃ (k : ℕ) (x : ℝ), 1 ≤ k ∧ 0 < x ∧ x ≤ b ∧
      1-x^i < (1-x^(i+1))^k ∧ (1-b^(i+1))^k ≤ 1-b^i := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/b)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  let x := min b (1/(2*k:ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ b := min_le_left _ _
  have h : (k:ℝ)*x < 1 := by
    have hz : x ≤ 1/(2*k:ℝ) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < (2*k:ℝ))).mp hz]
  exact ⟨k,x,by exact_mod_cast hk',hx,hx',small_side hx (by linarith) h _,
    big_side hb hb' ((div_lt_iff₀ hb).mp hk).le hi⟩

end Board

end
end Flagship.Containers.Test
