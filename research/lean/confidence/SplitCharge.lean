import SplitQuadratic

/-!
# Combining the two estimates for the cost of a branch
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem branch_ratio (hx : 1 ≤ x) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (h₁ : b * radix^z ≤ 1) (h₂ : b*radix*(1-z) ≤ x-z) : 1+x*b ≤ radix^x := by
  apply le_trans _ (radix_tangent hx)
  have ha := mul_le_mul_of_nonneg_left (Real.one_le_rpow radix_one hz) hb
  have hh : b ≤ 1 := by linarith
  rcases le_total (89/50) x with hu|hu
  · linarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ x)]
  rcases le_total (radix*b) 1 with hd|hd
  · unfold radix at hd
    linarith [mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ x)]
  have he : b*(1+29/50*z) ≤ 1 := by
    apply le_trans _ h₁
    refine mul_le_mul_of_nonneg_left ?_ hb
    rw [Real.rpow_def_of_pos radix_pos]
    linarith [Real.add_one_le_exp (log radix*z),mul_le_mul_of_nonneg_right radix_log hz]
  have hm := test_nonpos hb hd he h₂
  have hc := le_of_not_gt (fun h => hm.not_gt (test_increasing hx hu h))
  linarith

theorem branch_cost (hx : 1 ≤ x) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (ha : a ≤ radix^(L-x)) (hu : b ≤ radix^(L-x-z))
    (hc : b ≤ z*b+(x-z)*radix^(L-x-1)) : a+x*b ≤ radix^L := by
  let B := radix^(L-x)
  have h₀ := radix_pos
  have hB : 0 < B := Real.rpow_pos_of_pos h₀ _
  rw [Real.rpow_sub h₀] at hu
  rw [Real.rpow_sub h₀ (L-x) 1, Real.rpow_one] at hc
  have h₁ : b/B*radix^z ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hB,one_mul]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos h₀ z)).mp hu
  have h₂ : b/B*radix*(1-z) ≤ x-z := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hB]
    change b ≤ z*b+(x-z)*(B/radix) at hc
    rw [← mul_div_assoc] at hc
    linarith only [(le_div_iff₀ h₀).mp (sub_le_iff_le_add'.mpr hc)]
  have hh := mul_le_mul_of_nonneg_right (branch_ratio hx hz (div_nonneg hb hB.le) h₁ h₂) hB.le
  rw [add_mul,one_mul,mul_assoc x,div_mul_cancel₀ _ hB.ne'] at hh
  change a ≤ B at ha
  have he : radix^x * B = radix^L := by
    unfold B
    rw [←Real.rpow_add h₀,add_sub_cancel]
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
