import HeredityDouble

/-!
# A cubic logarithmic budget followed by unrestricted rank doubling
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


theorem cap_size (hl : 16 ≤ l) : 4*l^3 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ 2 l]
    have h₁ := Nat.mul_le_mul_right l hl
    have h₂ := Nat.mul_le_mul_right (l*l) hl
    nlinarith

theorem clock_size (hl : 16 ≤ l) (he : j = 4*l) (hi : i = (2*j)*(l+1)) :
    i ≤ l^3 ∧ j ≤ 2^l ∧ 1024 ≤ 2^l ∧ 2*l ≤ 2^l ∧ i + l^3 ≤ 2^l := by
  have hm := cap_size hl
  have h₀ : l ≤ l^3 := Nat.le_self_pow (by decide) _
  have h₁ : i ≤ l^3 := by
    rw [hi,he]
    nlinarith [Nat.mul_le_mul_right l hl, Nat.mul_le_mul_right (l*l) hl]
  have h₂ : 1024 ≤ 2^l :=
    (by decide : 1024 ≤ 2^16).trans (Nat.pow_le_pow_right (by decide) hl)
  omega

theorem clock_time (hl : 16 ≤ l) (he : j = 4*l) (hi : i = (2*j)*(l+1))
    (hq : 0 < q) (hp : 524288 * (l:ℝ)^3 * q ≤ p) (ha : a = p/(4*(l:ℝ)^3)) :
    512*j*q ≤ p ∧ 32*q ≤ a ∧
    2^l*p ≤ a*2^(2^l) ∧
    p/2 + (i:ℝ)*((↑(4*j:ℕ):ℝ)*(512*q)) ≤ p - (↑(l^3:ℕ):ℝ)*a := by
  have hl₀ : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have ha' : 0 < a := by rw [ha];positivity
  have hu : a * (4*(l:ℝ)^3) = p := by rw [ha,div_mul_cancel₀ _ (by positivity)]
  have hv : 4*(l:ℝ)^3 ≤ 2^l := by exact_mod_cast cap_size hl
  obtain ⟨_,_,_,h₂,_⟩ := clock_size hl he hi
  have h₄ : (l:ℝ) ≤ (l:ℝ)^3 := le_self_pow₀ (by exact_mod_cast (show 1 ≤ l by omega)) (by decide)
  have h₅ : 2^l*p ≤ a*2^(2^l) := by
    calc
      _ = a*((2:ℝ)^l * (4*(l:ℝ)^3)) := by rw [←hu];ring
      _ ≤ a*((2:ℝ)^l*2^l) := by gcongr
      _ ≤ _ := by
        rw [←pow_add,←two_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h₂) ha'.le
  refine ⟨?_,?_,h₅,?_⟩
  · rw [he];push_cast
    linarith [mul_le_mul_of_nonneg_right h₄ hq.le,show 0 ≤ (l:ℝ)*q by positivity]
  · rw [ha,le_div_iff₀ (by positivity)]
    linarith [show 0 ≤ (l:ℝ)^3*q by positivity]
  · rw [he];push_cast
    have h₆ : (i:ℝ)*l ≤ 16*(l:ℝ)^3 := by
      rw [hi,he];push_cast
      have h₇ : (16:ℝ) ≤ l := by exact_mod_cast hl
      nlinarith [mul_le_mul_of_nonneg_right h₇ (sq_nonneg (l:ℝ))]
    linarith [mul_le_mul_of_nonneg_right h₆ hq.le]

end
end Flagship.Containers.Routing.Sprinkle.Heredity
