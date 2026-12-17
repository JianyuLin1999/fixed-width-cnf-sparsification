import HeredityLengths

/-!
# Charging all endings using one-step loss at the arrival point
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


theorem invoice (ht : 0 < t) (ht' : t ≤ 1) (hq : 0 ≤ q) (hu : q ≤ t)
    (ha : 0 ≤ a) (hj : 6 ≤ j) (hk : j ≤ k) (hm : m = drops k j)
    (hr : ranked H W k) (hy : Legal H Y) (hd : 64*D H W t Y ≤ 2^j) :
    ∑ v ∈ records H W Y t m, mass H W a t j Y * ((1/16:ℝ)^k * q^(v.1+1)) ≤
      mass H W a t j Y * ((1/2:ℝ)^k * (q/t) * D H W t Y) := by
  let x := (gate H W Y t).card*q
  have hx : 0 ≤ x := by unfold x;positivity
  have hl : 0 ≤ D H W t Y := D_nn ht.le hy W
  have hy' := gate_price ht ht' hy hq W
  have hx' : x ≤ 2^(j-1) := by
    refine hy'.trans ?_
    have hu' : q/t ≤ 1 := (div_le_one ht).mpr hu
    have h₁ := mul_le_mul_of_nonneg_right hu' hl
    rw [show (2:ℝ)^j = 2^(j-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at hd
    linarith
  have hm' : m = k / j := by
    rw [hm,drops,max_eq_right (Nat.div_pos hk (by omega))]
  have hp := mass_nn ha ht.le H W Y j
  unfold records
  rw [sum_sigma]
  calc
    _ ≤ ∑ i ∈ range m, mass H W a t j Y * ((1/8:ℝ)^k * x^(i+1)) :=
      sum_le_sum fun i _ => record_level hr hq ht.le ha _ _ Y
    _ ≤ mass H W a t j Y * ((1/8:ℝ)^k * (2^k * x)) := by
      rw [←mul_sum,←mul_sum]
      have hb := lengths (by omega : 4 ≤ j) hm' hx hx'
      gcongr
    _ = mass H W a t j Y * ((1/4:ℝ)^k * x) := by
      rw [←mul_assoc ((1/8:ℝ)^k),←mul_pow];norm_num
    _ ≤ mass H W a t j Y * ((1/4:ℝ)^k * (32*(q/t)* D H W t Y)) := by
      unfold x;gcongr
    _ = mass H W a t j Y * ((1/4:ℝ)^k * 32 * (q/t) * D H W t Y) := by ring
    _ ≤ _ := by
      have hh : (32:ℝ) ≤ 2^k :=
        (by norm_num : (32:ℝ) ≤ 2^5).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h₂ : (1/4:ℝ)^k * 32 ≤ (1/2:ℝ)^k := by
        refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1/4:ℝ)^k)).trans_eq ?_
        rw [←mul_pow];norm_num
      gcongr

end
end Flagship.Containers.Routing.Sprinkle.Heredity
