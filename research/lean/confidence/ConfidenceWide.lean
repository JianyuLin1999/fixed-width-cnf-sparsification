import ConfidenceRange

/-!
# A geometrically small probability of a retry above the price scale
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

theorem wide_bill (d : ℕ) :
    (2:ℝ)^(d+d)/8^(d+1) ≤ Real.exp (-(((d+d:ℕ):ℝ)/4))/8 := by
  rw [pow_succ,←div_div,pow_add,←mul_pow,←div_pow,
    show (2:ℝ)*2/8=2⁻¹ by norm_num,inv_pow,Real.exp_neg]
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) d]

theorem wide_tax (hm : 1 ≤ M) (hu : 0 ≤ u) (ht : u ≤ t) (hd : k = d+d)
    (hl : 4*scale M t ≤ k) (he : C-B₀ = 9*M) :
    Real.exp (8*M) * (Real.exp (B₀-C) + u * ((2:ℝ)^k/8^(d+1))) ≤ 1 := by
  have h₁ : u ≤ Real.exp (Real.log (1+t)) := by
    rw [Real.exp_log (by linarith)];linarith
  have he₁ : Real.exp (8*M+(B₀-C)) ≤ 1/2 := by
    rw [show 8*M+(B₀-C) = -M by linarith,Real.exp_neg,one_div]
    apply (inv_le_inv₀ (by positivity) (by norm_num)).mpr
    linarith [Real.add_one_le_exp M]
  have he₂ : Real.exp (8*M)* (u *((2:ℝ)^k/8^(d+1))) ≤ 1/8 := by
    have hh := wide_bill d
    rw [←hd] at hh
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁ hh (by positivity)
      (Real.exp_pos _).le) (Real.exp_pos _).le)
    rw [←mul_div_assoc,←mul_div_assoc,←Real.exp_add,←Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_one_iff.mpr
    unfold scale at hl
    linarith
  rw [mul_add,←Real.exp_add]
  linarith

end
end Flagship.Containers.Routing.Precision
