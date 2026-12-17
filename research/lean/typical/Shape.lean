import ExactLower

/-!
# The entropy profile of the cardinality layers

All exponentials below use natural logarithms. The exponent scale
is r log n. The shape function does not depend on the base of the log.
-/
namespace Typical.Profile
open Finset Extensions Moments Packing Signal Induced Trim Filter
open scoped Classical Topology
noncomputable section
variable {k n j : ℕ} {x y z : ℝ}

def shape (k : ℕ) (x : ℝ) := x - x^k / k
def speed (k n : ℕ) := scale k n * Real.log n
def sizeExp (k : ℕ) (z : ℝ) (n : ℕ) := Real.exp (z * speed k n)

theorem speed_top (hk : 2 ≤ k) : Tendsto (speed k) atTop atTop :=
  (scale_top hk).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem shape_continuous (k : ℕ) : Continuous (shape k) := by
  unfold shape
  fun_prop

theorem maximal (hk : 2 ≤ k) (hx : 0 ≤ x) : shape k x ≤ shape k 1 := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hh := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) k
  rw [show 1+(x-1) = x by ring] at hh
  rw [shape,shape,one_pow]
  field_simp
  linarith

theorem decreasing (hk : 2 ≤ k) (hy : 1 < y) (hx : y < x) : shape k x < shape k y := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hy₀ : 0 < y := by linarith
  have hu : 0 < (x-y)/y := div_pos (by linarith) hy₀
  have hh := one_add_mul_le_pow (show -2 ≤ (x-y)/y by linarith) k
  have hc := mul_le_mul_of_nonneg_right hh (pow_pos hy₀ k).le
  rw [← mul_pow,show (1+(x-y)/y)*y = x by field_simp;ring,add_mul,one_mul,
    show (k:ℝ)*((x-y)/y)*y^k = k*(x-y)*y^(k-1) by
      conv_lhs => rw [show y^k = y^(k-1)*y by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      field_simp] at hc
  have hm := mul_lt_mul_of_pos_left (one_lt_pow₀ hy (show k-1 ≠ 0 by omega))
    (mul_pos hp (sub_pos.mpr hx))
  rw [shape,shape]
  field_simp
  linarith

theorem strict (hk : 2 ≤ k) (hy : 1 ≤ y) (hx : y < x) : shape k x < shape k y := by
  rcases hy.eq_or_lt with h|h
  · subst y
    obtain ⟨z,hz,hz'⟩ := exists_between hx
    exact (decreasing hk hz hz').trans_le (maximal hk (by linarith))
  exact decreasing hk h hx

theorem shape_boundary (hk : 2 ≤ k) : shape k (boundary k) = 0 := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [shape,show boundary k^k = boundary k^(k-1)*boundary k by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)],boundary_pow hk,mul_div_cancel_left₀ _ hp.ne',
    sub_self]

theorem speed_eq (hk : 2 ≤ k) (hn : 0 < n) :
    (scale k n)^k * Real.log 2 = k.factorial * (speed k n / k) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : (k.factorial:ℝ) = (k:ℝ)*(k-1).factorial := by
    have h := Nat.factorial_succ (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact_mod_cast h
  rw [show scale k n^k = scale k n^(k-1)*scale k n by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)],scale_power hk hn,hf,speed,logCoeff]
  field_simp

theorem edge_exp (hk : 2 ≤ k) (hn : 0 < n) (hx : (j:ℝ) ≤ x*scale k n) :
    (j.choose k:ℝ)*Real.log 2 ≤ x^k/k*speed k n := by
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (k.factorial:ℝ)*(j.choose k:ℝ) ≤ (j:ℝ)^k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose j k).symm.le.trans
      (Nat.descFactorial_le_pow j k)
  apply le_of_mul_le_mul_left _ hf
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (hc.trans (pow_le_pow_left₀ (by positivity) hx k)) hl.le).trans_eq
  rw [mul_pow,mul_assoc,speed_eq hk hn]
  ring

theorem edge_exp_lower (hk : 2 ≤ k) (hn : 0 < n) (hx : 0 ≤ x)
    (hr : 0 ≤ scale k n) (hj : x*scale k n ≤ ↑(j+1-k:ℕ)) :
    x^k/k*speed k n ≤ (j.choose k:ℝ)*Real.log 2 := by
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (↑(j+1-k:ℕ):ℝ)^k ≤ (k.factorial:ℝ)*(j.choose k:ℝ) := by
    exact_mod_cast (Nat.pow_sub_le_descFactorial j k).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose j k)
  apply le_of_mul_le_mul_left _ hf
  rw [← mul_assoc _ (j.choose k:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (mul_nonneg hx hr) hj k).trans hc) hl.le)
  rw [mul_pow,mul_assoc (x^k),speed_eq hk hn]
  exact le_of_eq (by ring)

end
end Typical.Profile
