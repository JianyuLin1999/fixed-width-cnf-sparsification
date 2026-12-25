import MixThreshold

/-!
# The product of the ratios for the retained subfamilies
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {f : I → ℝ} {B : Finset I}

theorem masked_sum (ht : 0 < t) (hu : t < 1) (ha : ∀ i ∈ J, 0 ≤ a i)
    (hf : ∀ i ∈ J, 0 ≤ f i ∧ f i ≤ 1)
    (hd : (∑ i ∈ J, a i * increment t (f i)) = b)
    (hy : 0 < y) (hi : y ≤ 1) (he : 1-t+t*y = exp (-b))
    (hm : ∀ i ∈ J, i ∉ B → y ≤ f i) :
    y ≤ exp (∑ i ∈ J, a i * log (if i ∈ B then 1 else f i)) := by
  have hy' : increment t y = b := by rw [increment,he,log_exp,neg_neg]
  have ht' : 0 ≤ b := hy' ▸ inc_nonneg ht.le hu hy.le hi
  rcases ht'.eq_or_lt with hb|hb
  · have h : ∀ i ∈ J, a i * log (if i ∈ B then 1 else f i) = 0 := by
      intro i hj
      by_cases hin : i ∈ B
      · simp [hin]
      rw [←hb,neg_zero,exp_zero] at he
      have h₁ : 1 ≤ y := (mul_le_mul_iff_right₀ ht).mp (by linarith)
      simp [hin,((hf i hj).2.antisymm (h₁.trans (hm i hj hin)))]
    rw [sum_eq_zero h,exp_zero]
    exact hi
  apply (Real.log_le_iff_le_exp hy).mp
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [mul_sum,←show (∑ i ∈ J, a i * increment t (f i)) * log y = b * log y by rw [hd],
    sum_mul]
  refine sum_le_sum fun i hj => ?_
  have hh := hf i hj
  have hx : y ≤ if i ∈ B then 1 else f i := by split <;> first | exact hi | exact hm i hj (by assumption)
  by_cases hin : i ∈ B
  · simp only [if_pos hin,log_one,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha i hj) (inc_nonneg ht.le hu hh.1 hh.2))
      (log_nonpos hy.le hi)
  rw [if_neg hin] at hx ⊢
  have hs := inc_slope ht.le hu hy hx hh.2
  rw [hy'] at hs
  nlinarith only [mul_le_mul_of_nonneg_left hs (ha i hj)]

end
end Flagship.Containers.Routing.Rounding.Mixture
