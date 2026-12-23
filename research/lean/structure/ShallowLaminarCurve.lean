import ShallowLaminarCost

/-!
# The integrated coefficient at multiplier four
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


def lin (q t : ℝ) := t - (3*q/4)*Real.log (t-5*q/4)

theorem lin_rate (hq : 0 < q) (ht : 2*q ≤ t) :
    HasDerivAt (lin q) ((t-2*q)/(t-5*q/4)) t := by
  have h₀ : 0 < t-5*q/4 := by linarith
  have h := (hasDerivAt_id' t).sub
    ((((hasDerivAt_id' t).sub_const (5*q/4)).log h₀.ne').const_mul (3*q/4))
  refine h.congr_deriv ?_
  rw [eq_div_iff h₀.ne',sub_mul,mul_assoc,div_mul_cancel₀ _ h₀.ne']
  ring

theorem log_piece : Real.log (11/3) ≤ 4/3 := by
  have he : (27:ℝ)/10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h : (11/3:ℝ)^3 ≤ Real.exp 4 := by
    rw [show (4:ℝ) = ↑(4:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact (show (11/3:ℝ)^3 ≤ (27/10)^4 by norm_num).trans
      (pow_le_pow_left₀ (by positivity) he 4)
  have hh := (Real.log_le_iff_le_exp (by norm_num : 0 < (11/3:ℝ)^3)).mpr h
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

theorem lin_floor (hq : 0 < q) (ht : 4*q ≤ t) :
    t/4 ≤ lin q t - lin q (2*q) := by
  have hp : 0 < t-5*q/4 := by linarith
  have hw : 0 < 11*q/4 := by positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hp hw)
  rw [Real.log_div hp.ne' hw.ne'] at h₁
  have h₂ : Real.log (11*q/4) - Real.log (3*q/4) ≤ 4/3 := by
    rw [←Real.log_div hw.ne' (by positivity),show (11*q/4)/(3*q/4) = 11/3 by field_simp]
    exact log_piece
  have hl := mul_le_mul_of_nonneg_left h₁ hw.le
  rw [mul_sub _ _ 1,mul_div_cancel₀ _ hw.ne'] at hl
  unfold lin
  rw [show 2*q-5*q/4 = 3*q/4 by ring]
  linarith only [ht,hl,mul_le_mul_of_nonneg_left h₂ hq.le]

end
end Flagship.Containers.Routing.Traces
