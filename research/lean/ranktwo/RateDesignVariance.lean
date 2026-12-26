import RateDesignCentered

/-!
# A second-moment estimate for one class of the design
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

theorem variance (hm : 0 < m) {L : ℝ} {f : Fin n → ℝ} (hf : ∀ j, |f j| ≤ L) :
    (∑ x : Word n m, (∑ j, f j * center (x j)) ^ 2) ≤ n * (m : ℝ)^n * L^2 := by
  let r (x : Word n m) (j : Fin n) := f j * center (x j)
  have he (j k : Fin n) (h : k ≠ j) : ∑ x : Word n m, r x j * r x k = 0 := by
    calc
      _ = f j * f k * ∑ x : Word n m, center (x j) * center (x k) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun x _ => by dsimp [r]; ring
      _ = 0 := by rw [orthogonal hm (Ne.symm h),mul_zero]
  have hj (j : Fin n) :
      (∑ x : Word n m, r x j * ∑ k, r x k) ≤ (m : ℝ)^n * L^2 := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm,sum_eq_single j (fun k _ hk => he j k hk) (by simp)]
    calc
      _ ≤ ∑ _x : Word n m, L^2 := by
        refine sum_le_sum fun x _ => ?_
        unfold r
        rw [←sq,mul_pow]
        have hq : f j ^ 2 ≤ L^2 := sq_le_sq.mpr ((hf j).trans (le_abs_self _))
        exact (mul_le_of_le_one_right (sq_nonneg _) (center_sq hm _)).trans hq
      _ = _ := by rw [sum_const,nsmul_eq_mul,word_count]
  calc
    _ = ∑ j, ∑ x : Word n m, r x j * ∑ k, r x k := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [sq,←sum_mul]
    _ ≤ ∑ _j : Fin n, (m : ℝ)^n * L^2 := sum_le_sum fun j _ => hj j
    _ = _ := by simp [mul_assoc]

theorem word_bound (hm : 0 < m) {L R : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R)
    {f : Fin n → ℝ} {g : Word n m → ℝ} (hf : ∀ j, |f j| ≤ L) (hg : ∀ x, |g x| ≤ R) :
    |∑ x, g x * ∑ j, f j * center (x j)| ≤ R * L * (m : ℝ)^n * √n := by
  have hc := sum_mul_sq_le_sq_mul_sq univ g (fun x => ∑ j, f j * center (x j))
  have hg' : ∑ x, g x ^ 2 ≤ (m : ℝ)^n * R^2 := by
    calc
      _ ≤ ∑ _x : Word n m, R^2 := sum_le_sum fun x _ =>
        sq_le_sq.mpr ((hg x).trans (le_abs_self _))
      _ = _ := by rw [sum_const,nsmul_eq_mul,word_count]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine hc.trans ((mul_le_mul hg' (variance hm hf) (by positivity) (by positivity)).trans ?_)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
