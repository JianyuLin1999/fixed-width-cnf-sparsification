import UnionLoss

/-!
# Independent incidence labels

An edge is absent with probability exp(-q). This parametrization makes
all avoidance probabilities exact without conditioning on a sample size.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E] {q : ℝ}

def source (q : ℝ) (H : Finset E) :=
  Real.exp (-q*size E) * (Real.exp q - 1)^H.card

omit [DecidableEq E] in
theorem source_nn (hq : 0 ≤ q) (H : Finset E) : 0 ≤ source q H :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp hq)) _)

omit [Fintype E] in
theorem intersection_power (H D : Finset E) (z : ℝ) :
    z^(H ∩ D).card = ∏ e ∈ H, if e ∈ D then z else 1 := by
  rw [← prod_filter,prod_const,filter_mem_eq_inter]

omit [DecidableEq E] in
theorem product_expectation (q : ℝ) (f : E → ℝ) :
    ∑ H : Finset E, source q H * (∏ e ∈ H, f e) =
      ∏ e, (Real.exp (-q) + (1-Real.exp (-q))*f e) := by
  have h (H : Finset E) : source q H * (∏ e ∈ H, f e) =
      Real.exp (-q*size E) * ∏ e ∈ H, ((Real.exp q-1)*f e) := by
    rw [prod_mul_distrib,prod_const,source,mul_assoc]
  simp_rw [h]
  rw [← mul_sum,← powerset_univ,← prod_one_add]
  have he : Real.exp (-q*size E) = ∏ _e : E, Real.exp (-q) := by
    rw [prod_const,card_univ,← Real.exp_nat_mul,size,mul_comm]
  rw [he,← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  have hv : Real.exp (-q)*Real.exp q = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linarith only [congrArg (fun y => y*f e) hv]

theorem generating (D : Finset E) (q z : ℝ) :
    ∑ H : Finset E, source q H * z^(H ∩ D).card =
      (Real.exp (-q)+(1-Real.exp (-q))*z)^D.card := by
  simp_rw [intersection_power]
  rw [product_expectation]
  have h (e : E) : Real.exp (-q)+(1-Real.exp (-q))*(if e ∈ D then z else 1) =
      if e ∈ D then Real.exp (-q)+(1-Real.exp (-q))*z else 1 := by split <;> ring
  simp_rw [h]
  rw [← prod_filter,prod_const]
  simp

omit [DecidableEq E] in
theorem total (q : ℝ) : mass (source (E:=E) q) univ = 1 := by
  simpa [mass] using product_expectation q (fun _ : E => 1)

theorem avoidance (D : Finset E) (q : ℝ) :
    mass (source q) (univ.filter fun H => Disjoint H D) =
      Real.exp (-q*D.card) := by
  have hm (H : Finset E) : (0:ℝ)^(H ∩ D).card = if Disjoint H D then 1 else 0 := by
    simp only [zero_pow_eq,card_eq_zero,disjoint_iff_inter_eq_empty]
  have h := generating D q 0
  simp_rw [hm,mul_ite,mul_one,mul_zero] at h
  rw [mass,sum_filter,h,add_zero,← Real.exp_nat_mul,mul_comm]

end
end Robust
