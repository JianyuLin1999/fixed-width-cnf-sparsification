import RepairKernel

/-!
# A balance penalty valid even for very small or empty sides
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def upperRate (t : ℝ) := t^2+4*t

theorem upperRate_pos (ht : 0 < t) : 0 < upperRate t := by unfold upperRate; positivity

theorem product_clip (a b : ℝ) :
    1 - min a 1 * min b 1 ≤ |1-a| + |1-b| := by
  have hh (x : ℝ) : 1-min x 1 ≤ |1-x| := by
    rcases le_total x 1 with h|h
    · rw [min_eq_left h]; exact le_abs_self _
    rw [min_eq_right h,sub_self]
    exact abs_nonneg _
  have hm := mul_le_mul_of_nonneg_left (min_le_right a 1)
    (sub_nonneg.mpr (min_le_right b 1))
  linarith only [hm,hh a,hh b]

theorem skew_small (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 1/2 ∨ b ≤ 1/2) : a*b ≤ skew a b := by
  unfold skew
  rcases h with h|h
  · have hv : a ≤ |1-a| := by linarith [le_abs_self (1-a)]
    linarith only [mul_le_mul_of_nonneg_left hv hb,mul_nonneg ha (abs_nonneg (1-b))]
  have hv : b ≤ |1-b| := by linarith [le_abs_self (1-b)]
  linarith only [mul_le_mul_of_nonneg_left hv ha,mul_nonneg hb (abs_nonneg (1-a))]

theorem kernel_cost (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    exp (-((t-rebate t)*(min a 1*min b 1) + upperRate t*skew a b)) ≤ kernel (t*a) (t*b) := by
  have hc := curve_pos ht
  have hn := skew_nn ha hb
  have hp : 0 ≤ min a 1*min b 1 := mul_nonneg (le_min ha zero_le_one) (le_min hb zero_le_one)
  unfold upperRate
  by_cases h : a ≤ 1/2 ∨ b ≤ 1/2
  · apply le_trans _ (kernel_floor (mul_nonneg ht.le ha) (mul_nonneg ht.le hb))
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (skew_small ha hb h) (sq_nonneg t),
      mul_nonneg ht.le hn,mul_nonneg hc.le hp]
  push Not at h
  have hh : |1-a|+|1-b| ≤ 2*skew a b := by
    unfold skew
    linarith only [mul_le_mul_of_nonneg_right h.1.le (abs_nonneg (1-b)),
      mul_le_mul_of_nonneg_right h.2.le (abs_nonneg (1-a))]
  apply le_trans _ (kernel_unit ht.le ha hb)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (product_clip a b) hc.le,
    mul_nonneg (rebate_pos ht).le (add_nonneg (abs_nonneg (1-a)) (abs_nonneg (1-b))),
    mul_le_mul_of_nonneg_left hh ht.le,mul_nonneg (sq_nonneg t) hn]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
