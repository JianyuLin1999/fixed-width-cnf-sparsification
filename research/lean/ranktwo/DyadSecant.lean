import DyadFloor

/-!
# Exponential slopes above and below the cost of a singleton
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem bulk_slope (hz : 0 < z) (hz' : z ≤ 1/16) (hb : log 2 + 4*z ≤ b)
    (hd : 1-z ≤ δ) : 1+(1+z)*δ ≤ exp (b*δ) := by
  have he : log 2 + z ≤ b*(1-z) := by
    nlinarith [log_two_lt_d9,mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1-z)]
  have hx := exp_le_exp.mpr he
  rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)] at hx
  have hy : 1+(1+z)*(1-z) ≤ exp (b*(1-z)) := by nlinarith [add_one_le_exp z]
  have h : 0 < 1-z := by linarith
  have hd0 : 0 < δ := h.trans_le hd
  have hc := convexOn_exp.2 (Set.mem_univ (b*δ)) (Set.mem_univ 0)
    (div_pos h hd0).le (sub_nonneg.mpr ((div_le_one hd0).mpr hd))
    (show (1-z)/δ+(1-(1-z)/δ)=1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at hc
  rw [show (1-z)/δ * (b*δ) = b*(1-z) by field_simp] at hc
  have ha := hy.trans hc
  field_simp at ha
  rw [mul_comm δ b] at ha
  apply le_of_mul_le_mul_left _ h
  linarith

theorem site_slope (hz : 0 < z) (hz' : z ≤ 1/16) (hb : log 2 + 4*z ≤ b)
    (hd : 0 ≤ δ) (ha : 0 ≤ a) (ha' : a ≤ c) (hc : a ≤ exp (-(b*δ))*c) :
    δ*a ≤ (1-z/2)*(c-a)+2*(if δ < 1-z then (1:ℝ) else 0)*(c-a) := by
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)] at hc
  split
  · have hl : 1/2 ≤ b := by linarith [log_two_gt_d9]
    have hf : 1+δ/2 ≤ exp (b*δ) := by
      linarith [add_one_le_exp (b*δ),mul_le_mul_of_nonneg_right hl hd]
    linarith [mul_le_mul_of_nonneg_right hf ha,
      mul_nonneg (by linarith : 0 ≤ 1-z/2) (sub_nonneg.mpr ha')]
  · next h =>
    have hf := (mul_le_mul_of_nonneg_right (bulk_slope hz hz' hb (le_of_not_gt h)) ha).trans hc
    have hg : (1+z)*(δ*a) ≤ c-a := by linarith
    have hm : 1 ≤ (1-z/2)*(1+z) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1-z/2),
      mul_le_mul_of_nonneg_right hm (mul_nonneg hd ha)]

end
end Flagship.Containers.Routing.Precision.Dyad
