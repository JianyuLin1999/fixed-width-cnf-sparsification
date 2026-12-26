import RepairSkew

/-!
# Exponential bounds for the avoidance of a complete block
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def kernel (a b : ℝ) := 1 - (1-exp (-a))*(1-exp (-b))

theorem kernel_symm (a b : ℝ) : kernel a b = kernel b a := by
  rw [kernel,kernel,mul_comm]

theorem kernel_floor (ha : 0 ≤ a) (hb : 0 ≤ b) : exp (-(a*b)) ≤ kernel a b := by
  have hp := (exp_pos (-b)).le
  have hq := exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-a)) hp
    (sub_nonneg.mpr hq) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
  apply le_trans _ (h.trans (show exp (-b) + (1-exp (-b))*exp (-a) ≤ kernel a b by
    unfold kernel
    exact le_of_eq (by ring)))
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-b)) ha]

theorem kernel_step (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : a ≤ x + c) :
    exp (-c) * kernel x b ≤ kernel a b := by
  have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  have h₂ := exp_le_one_iff.mpr (neg_nonpos.mpr hc)
  have h₃ : exp (-c)*exp (-x) ≤ exp (-a) := by rw [←exp_add,exp_le_exp]; linarith
  unfold kernel
  linarith only [mul_le_mul_of_nonneg_right h₂ (exp_pos (-b)).le,
    mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h₁)]

theorem kernel_unit (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    exp (-((t-rebate t)+t*(|1-a|+|1-b|))) ≤ kernel (t*a) (t*b) := by
  have aux {x : ℝ} (hx : 0 ≤ x) : t*x ≤ t+t*|1-x| := by
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (1-x)) ht,
      mul_nonneg ht hx]
  have h₁ := kernel_step (mul_nonneg ht hb) (mul_nonneg ht (abs_nonneg _)) (aux ha)
  have h₂ := kernel_step ht (mul_nonneg ht (abs_nonneg _)) (aux hb)
  rw [kernel_symm (t*b) t] at h₂
  rw [show -((t-rebate t)+t*(|1-a|+|1-b|)) =
      -(t*|1-a|) + (-(t*|1-b|) + -(t-rebate t)) by ring,exp_add,exp_add,pair_curve ht,pow_two]
  exact (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans h₁

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
