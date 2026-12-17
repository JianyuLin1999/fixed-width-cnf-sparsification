import HeredityCode

/-!
# Summing variable lengths with one factor proportional to the loss
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


theorem record_level (hr : ranked H W k) (hq : 0 ≤ q) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (j i : ℕ) (Y : Finset V) :
    ∑ _ ∈ (powersetCard (i+1) (gate H W Y t)).sigma (fun T => (found H (Y ∪ T)).powerset),
      mass H W a t j Y * ((1/16:ℝ)^k * q^(i+1)) ≤
      mass H W a t j Y * ((1/8:ℝ)^k * ((gate H W Y t).card * q)^(i+1)) := by
  have hm := mass_nn ha ht H W Y j
  have hc : (card ((powersetCard (i+1) (gate H W Y t)).sigma
      (fun T => (found H (Y ∪ T)).powerset))) ≤ (gate H W Y t).card^(i+1) * 2^k := by
    rw [card_sigma]
    calc
      _ ≤ ∑ _ ∈ powersetCard (i+1) (gate H W Y t), 2^k := by
        refine sum_le_sum fun T _ => ?_
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (found_size (fun E he => (hr E he).2.2) _)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,card_powersetCard]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (by positivity :
    0 ≤ mass H W a t j Y * ((1/16:ℝ)^k * q^(i+1)))).trans_eq ?_
  push_cast
  rw [show (1/8:ℝ) = (1/16)*2 by norm_num,mul_pow,mul_pow]
  ring

theorem lengths (hj : 4 ≤ j) (hm : m = k / j) (hx : 0 ≤ x) (hd : x ≤ 2^(j-1)) :
    ∑ i ∈ range m, x^(i+1) ≤ (2:ℝ)^k * x := by
  have hu : m ≤ 2^m := Nat.lt_two_pow_self.le
  have hm' : j*m ≤ k := by rw [hm];exact Nat.mul_div_le _ _
  by_cases h : m = 0
  · rw [h,range_zero,sum_empty];positivity
  calc
    _ ≤ ∑ _ ∈ range m, (2:ℝ)^((j-1)*(m-1)) * x := by
      refine sum_le_sum fun i hi => ?_
      rw [pow_succ,pow_mul]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hx hd i).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by have := mem_range.mp hi;omega))) hx
    _ = (m * (2:ℝ)^((j-1)*(m-1))) * x := by rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (show (m:ℝ) ≤ 2^m by exact_mod_cast hu) (by positivity : 0 ≤ (2:ℝ)^((j-1)*(m-1)))).trans ?_) hx
      rw [←pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h₁ := Nat.mul_le_mul_left (j-1) (Nat.sub_le m 1)
      have hu' : m ≤ j*m := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.sub_mul j 1 m,one_mul] at h₁
      omega

end
end Flagship.Containers.Routing.Sprinkle.Heredity
