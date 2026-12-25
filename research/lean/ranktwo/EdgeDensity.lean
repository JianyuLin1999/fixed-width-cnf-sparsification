import EdgeRates

/-!
# Truncated exponential densities and their stochastic order
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def cdf (t s u : ℝ) :=
  if u = 0 then s/t else (1-exp (-(s*u)))/(1-exp (-(t*u)))

def density (t s u : ℝ) := exp ((t-s)*u)*rate t u

theorem den_pos (ht : 0 < t) (hu : 0 < u) : 0 < 1-exp (-(t*u)) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht hu)))

theorem cdf_zero (t u : ℝ) : cdf t 0 u = 0 := by simp [cdf]

theorem cdf_full (ht : 0 < t) (hu : 0 ≤ u) : cdf t t u = 1 := by
  rcases hu.eq_or_lt with rfl|hp
  · simp [cdf,ht.ne']
  rw [cdf,if_neg hp.ne',div_self (den_pos ht hp).ne']

theorem cdf_d (ht : 0 < t) (hu : 0 ≤ u) (s : ℝ) :
    HasDerivAt (fun r => cdf t r u) (density t s u) s := by
  rcases hu.eq_or_lt with rfl|hp
  · simpa only [cdf,if_true,density,rate,mul_zero,kzero,exp_zero,one_mul] using
      (hasDerivAt_id' s).div_const t
  simp only [cdf,if_neg hp.ne']
  have h := (((hasDerivAt_id' s).mul_const u).neg.exp.const_sub 1).div_const (1-exp (-(t*u)))
  apply h.congr_deriv
  simp only [density,Pi.neg_apply]
  have hd := den_pos ht hp
  rw [div_eq_iff hd.ne',sub_mul,exp_sub,exp_neg,exp_neg]
  field_simp
  rw [mul_comm u t]
  exact (rate_id ht hp.le).symm

theorem balance (ht : 0 < t) (hu : 0 ≤ u) (s : ℝ) :
    u + rate t u - density t s u = u*cdf t s u := by
  rcases hu.eq_or_lt with rfl|hp
  · simp [density]
  rw [density,cdf,if_neg hp.ne',←mul_div_assoc,eq_div_iff (den_pos ht hp).ne',
    sub_mul t s,exp_sub,exp_neg,exp_neg]
  field_simp
  rw [mul_comm u s,mul_comm u t]
  have he := rate_id ht hp.le
  linarith only [he,congrArg (· * exp (s*u)) he,congrArg (· * exp (t*u)) he,
    congrArg (· * (exp (s*u)*exp (t*u))) he]

theorem hit_d (hu : 0 < u) (hs : 0 ≤ s) :
    HasDerivAt (fun v => 1-exp (-(s*v))) ((1-exp (-(s*u)))*rate u s) u := by
  apply (((hasDerivAt_id' u).const_mul s).neg.exp.const_sub 1).congr_deriv
  simp only [Pi.neg_apply]
  have h := rate_id hu hs
  rw [mul_comm u s] at h
  rw [exp_neg]
  field_simp
  linarith only [h]

theorem cdf_du (hu : 0 < u) (ht : 0 < t) (hs : 0 ≤ s) :
    HasDerivAt (cdf t s) (cdf t s u * (rate u s - rate u t)) u := by
  have hd := den_pos ht hu
  have hh := (hit_d hu hs).div (hit_d hu ht.le) hd.ne'
  refine (hh.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [cdf,if_neg hu.ne']
    field_simp
  filter_upwards [lt_mem_nhds hu] with v hv using if_neg (ne_of_gt hv)

theorem cdf_mono (ht : 0 < t) (hs : 0 ≤ s) (hs' : s ≤ t)
    (hx : 0 ≤ x) (hy : x ≤ y) : cdf t s x ≤ cdf t s y := by
  rcases hx.eq_or_lt with rfl|hp
  · rcases hy.eq_or_lt with rfl|h
    · exact le_rfl
    rw [cdf,if_pos rfl,cdf,if_neg h.ne',le_div_iff₀ (den_pos ht h),mul_comm]
    exact segment ht hs hs' y
  apply rising hy (g:=fun u => cdf t s u * (rate u s - rate u t))
    (fun u hu => cdf_du (hp.trans_le hu.1) ht hs)
  intro u hu
  have h := hp.trans_le hu.1
  refine mul_nonneg ?_ (sub_nonneg.mpr (rate_dec h hs hs'))
  rw [cdf,if_neg h.ne']
  exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hs h.le)))) (den_pos ht h).le

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
