import LogRankGain

/-!
# An explicit exponent for the loss in the leading coefficient
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def admissible (b : ℝ) := 0 < b ∧ b ≤ 1/2 ∧ (8:ℝ)^b/4+(16:ℝ)^b/8 ≤ 1

theorem twelfths : admissible (5/12) := by
  have he (x : ℝ) (hx : 0 ≤ x) : (x^((5:ℝ)/12))^(12:ℕ) = x^(5:ℕ) := by
    rw [←rpow_natCast,←rpow_mul hx,show ((5:ℝ)/12)*(↑(12:ℕ):ℝ) = ↑(5:ℕ) by norm_num,
      rpow_natCast]
  have h₁ : (8:ℝ)^((5:ℝ)/12) ≤ 119/50 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (12:ℕ) ≠ 0 by decide)).mp
    rw [he _ (by norm_num)]
    norm_num
  have h₂ : (16:ℝ)^((5:ℝ)/12) ≤ 159/50 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (12:ℕ) ≠ 0 by decide)).mp
    rw [he _ (by norm_num)]
    norm_num
  exact ⟨by norm_num,by norm_num,by linarith⟩

def error (b z : ℝ) := 5*z^b - 2*√z

theorem error_base (hb : admissible b) (hz : 1/16 ≤ z) (hz' : z ≤ 1) :
    2/3 ≤ error b z := by
  have hs : 1/4 ≤ √z := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hl : √z ≤ z^b := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_ge (by linarith) hz' hb.2.1
  unfold error
  linarith

theorem error_step (hb : admissible b) (hz : 0 < z) :
    3*√z/8 + error b (8*z)/4 + error b (16*z)/8 ≤ error b z := by
  have h₁ : (11:ℝ)/4 ≤ √8 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₂ : √(16:ℝ) = 4 := by norm_num
  have h₃ := mul_le_mul_of_nonneg_right hb.2.2 (rpow_pos_of_pos hz b).le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg z)
  unfold error
  rw [mul_rpow (by norm_num) hz.le,mul_rpow (by norm_num) hz.le,
    sqrt_mul (by norm_num),sqrt_mul (by norm_num),h₂]
  linarith only [h₃,h₄]

end
end Flagship.Containers.Routing.Erasure
