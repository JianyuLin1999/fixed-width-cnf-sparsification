import ConfidenceSpeed

/-!
# Two useful ranges of intensities
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

theorem toll (hk : 0 < x) (ht : 0 < t) :
    x/2 + x/2*(Real.log t - Real.log (x/2)) ≤ 7/5*x + t/16 := by
  have hl : Real.log (16:ℝ) ≤ 14/5 := by
    rw [show (16:ℝ) = 2^(4:ℕ) by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h := Real.log_le_sub_one_of_pos (show 0 < t/(x/2)/16 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_div ht.ne' (by positivity)] at h
  have h₁ := mul_le_mul_of_nonneg_left h hk.le
  rw [mul_sub x (t / (x/2)/16),show x*(t/(x/2)/16)=t/8 by field_simp;ring] at h₁
  linarith [mul_le_mul_of_nonneg_left hl hk.le]

theorem basic (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hk : 1 ≤ k) (ht : 0 ≤ t) (ht₀ : 0 ≤ T) :
    survive H W w t ≤ Real.exp (-((15/16*t-7/5*k)*T)) := by
  have hs := Profile.safe hr.base ht (fun v _ => hw v)
  rw [← Real.log_le_iff_le_exp hs.1,le_neg]
  change _ ≤ Dloss H W w t
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  by_cases h : (k:ℝ)/2 ≤ t
  · apply le_trans _ (integrated hr hw hc hk h)
    exact mul_le_mul_of_nonneg_right (by
      linarith [toll hp (show 0 < t by linarith)]) ht₀
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht₀).trans hs.2

theorem transient (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hk : 1 ≤ k) (ht : 0 ≤ t) (hu : t ≤ 9*k) (ht₀ : 0 ≤ T) :
    survive H W w t ≤ Real.exp (-(t*T) + 2*k*T) :=
  (basic hr hw hc hk ht ht₀).trans (Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_right hu ht₀,show 0 ≤ (k:ℝ)*T by positivity]))

theorem seven (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hk : 1 ≤ k) (ht : (45:ℝ)/7*k ≤ t) (ht₀ : 0 ≤ T) :
    survive H W w t ≤ Real.exp (-(5/7*t*T)) :=
  (basic hr hw hc hk (by linarith [Nat.cast_nonneg (α:=ℝ) k]) ht₀).trans
   (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ht ht₀,show 0 ≤ (k:ℝ)*T by positivity]))

end
end Flagship.Containers.Routing.Precision
