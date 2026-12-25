import EdgeSlope
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Rounding traces of symmetric contractions to even integers
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

open Matrix WithLp
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem threshold (hx : |x| ≤ 1) :
    |(x^2+x^3) - 2*(if 1/2 < x then 1 else 0)| ≤ 16*(x^2-x^4) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  split
  next h =>
    have h₀ : 0 ≤ 2 - x^2 - x^3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ x^2+2*x+2 by nlinarith)]
    have ha : x^2 + 2*x + 2 ≤ 16*x^2*(1+x) := by
      have hh : 1/4 < x^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hh.le (show 0 ≤ 1+x by linarith)]
    rw [mul_one,abs_of_nonpos (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)]
  next h =>
    have ha := mul_nonneg (sq_nonneg x) (show 0 ≤ 1+x by linarith)
    rw [mul_zero,sub_zero,abs_of_nonneg (by linarith only [ha])]
    linarith only [ha,mul_nonneg ha (show 0 ≤ 1/2-x by linarith)]

theorem trace_power (ha : A.IsHermitian) (k : ℕ) :
    (A^k).trace = ∑ i, ha.eigenvalues i ^ k := by
  conv_lhs =>
    rw [ha.spectral_theorem,←map_pow,Unitary.conjStarAlgAut_apply,trace_mul_comm,←Matrix.mul_assoc]
  simp [diagonal_pow]

theorem trace_integer (ha : A.IsHermitian) (hb : ∀ i, |ha.eigenvalues i| ≤ 1) :
    ∃ n : ℕ, |(A^2).trace + (A^3).trace - 2*n| ≤ 16*((A^2).trace - (A^4).trace) := by
  refine ⟨#(univ.filter (fun i => 1/2 < ha.eigenvalues i)),?_⟩
  rw [trace_power ha,trace_power ha,trace_power ha,←Finset.sum_boole,←sum_add_distrib,
    Finset.mul_sum,←sum_sub_distrib,←sum_sub_distrib,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => threshold (hb i))

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
