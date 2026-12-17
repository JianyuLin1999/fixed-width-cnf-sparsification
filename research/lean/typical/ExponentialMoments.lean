import SurvivalMargins

/-!
# Polynomially small error in the short-marginal approximation
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}
open Packing
variable {σ η z : ℝ}
variable {l : ℕ} (m : Margins n j t h β γ σ Z)


include m
theorem Margins.one : 1 ≤ Z := by linarith [m.big]
theorem Margins.zpos : 0 < Z := zero_lt_one.trans_le m.one
theorem Margins.rpos : 0 < scale 2 n := zero_lt_one.trans_le m.lower

theorem Margins.polyBound {s : ℕ} (hs : s ≤ 4) :
    16*scale 2 n^s ≤ Z :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m.lower hs) (by norm_num)).trans m.poly

theorem Margins.nPower {s : ℕ} (hs : s ≤ 32) : Z^s ≤ n :=
  (pow_le_pow_right₀ m.one hs).trans m.small

theorem Margins.error : 0 < (Z^3)⁻¹ := by have := m.zpos; positivity
theorem Margins.smallError : (Z^3)⁻¹ ≤ 1/2 := by
  rw [← one_div,one_div_le_one_div (by have := m.zpos; positivity) (by have := m.zpos; positivity)]
  exact le_trans (by linarith [m.big] : (2:ℝ) ≤ Z) (le_self_pow₀ m.one (by decide))

theorem Margins.errVar : (Z^3)⁻¹ ≤ varianceRate (scale 2 n) := by
  rw [varianceRate,inv_le_inv₀ (by have := m.zpos; positivity) (by have := m.rpos; positivity)]
  exact le_trans (by linarith [m.poly,show 0 ≤ scale 2 n^4 by positivity] : scale 2 n^4 ≤ Z)
    (le_self_pow₀ m.one (by decide))

theorem Margins.collision :
    j ≤ n ∧ (j:ℝ)^2 ≤ ((Z^3)⁻¹)^4*n := by
  have hj : (j:ℝ)^2 ≤ Z := by
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg j) m.upper 2,
      m.polyBound (show 2 ≤ 4 by decide),sq_nonneg (scale 2 n)]
  have h : 0 < j := (Nat.zero_lt_succ t).trans_le m.level
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp
    ((le_self_pow₀ (by exact_mod_cast h : (1:ℝ) ≤ j) (by decide : 2 ≠ 0)).trans
      (hj.trans ((pow_one Z).ge.trans (m.nPower (by decide : 1 ≤ 32))))),?_⟩
  rw [inv_pow,← pow_mul,inv_mul_eq_div,le_div_iff₀ (by have := m.zpos;positivity)]
  apply (mul_le_mul_of_nonneg_right hj (by have := m.zpos; positivity : 0 ≤ Z^(3*4))).trans
  rw [← pow_succ']
  exact m.nPower (by decide)

theorem Margins.sparse (hi : i ≤ t+1) (hl : i+l = j) :
    Sparse n 2 i l 2 (repeatCost σ n) (((Z^3)⁻¹)^4) := by
  have hw : 0 ≤ repeatCost σ n := (Real.exp_pos _).le
  have hp := m.zpos
  have hr := m.rpos
  have hu : (l:ℝ) ≤ 2*scale 2 n := (Nat.cast_le.mpr (by omega : l ≤ j)).trans m.upper
  have h₁ : (2:ℝ)*l*l ≤ Z := by
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg l) hu 2,m.polyBound (show 2 ≤ 4 by decide),
      sq_nonneg (scale 2 n)]
  have h₂ : (l:ℝ)*(2*l*l) ≤ Z := by
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg l) hu 3,m.polyBound (show 3 ≤ 4 by decide)]
  have h₃ := le_self_pow₀ m.one (show (14:ℕ) ≠ 0 by decide)
  refine ⟨m.size,hw,by positivity,secant_scale (le_refl 2) m.size (by simpa using m.secant)
    ((Nat.cast_le.mpr hi).trans m.first) (by rw [hl]; exact m.last),?_,?_⟩
  · rw [mul_div_assoc,repeat_ratio m.size,mul_one_div,div_le_one (Real.exp_pos _)]
    norm_num
    exact h₁.trans (h₃.trans m.var)
  rw [mul_div_assoc,repeat_ratio m.size,← mul_assoc,mul_one_div,
    div_le_iff₀ (Real.exp_pos _),inv_pow,← pow_mul,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  norm_num
  apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ Z^12)).trans
  rw [← pow_succ']
  exact (pow_le_pow_right₀ m.one (by decide : 13 ≤ 14)).trans m.var

theorem Margins.probability (hi : i ≤ t+1) :
    prob (fails (Close i (j-i) ((Z^3)⁻¹) : Graph n 2 → Prop)) ≤
      3*varianceRate (scale 2 n) := by
  have he := Nat.add_sub_of_le (hi.trans m.level)
  have hh := m.collision
  exact (tv_probability m.error (m.sparse hi he) (by linarith [m.smallError])
    (by rw [he];exact hh.1) (by rw [he];exact hh.2)).trans
    (mul_le_mul_of_nonneg_left m.errVar (by norm_num))

end
end Typical.Survival
