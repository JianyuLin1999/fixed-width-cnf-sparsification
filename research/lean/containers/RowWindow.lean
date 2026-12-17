import ExactCloning

/-!
# Elementary estimates at the point where a row is empty with probability 1/r
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


def window (r : ℕ) : ℝ := Real.log r / r

theorem window_facts (hr : 2 ≤ r) :
    0 < window r ∧ window r ≤ 1 ∧ r * window r = Real.log r := by
  have hp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hx : 0 < (r:ℝ) := by linarith
  unfold window
  exact ⟨div_pos (Real.log_pos (by linarith)) hx,
    (div_le_iff₀ hx).mpr (by linarith [Real.log_le_sub_one_of_pos hx]),
    mul_div_cancel₀ _ hx.ne'⟩

theorem window_bill (hr : 2 ≤ r) :
    Real.log r / 2 ≤ r * chance (window r) := by
  obtain ⟨ha,hb,he⟩ := window_facts hr
  linarith [mul_le_mul_of_nonneg_left (chance_half ha.le hb) (Nat.cast_nonneg (α:=ℝ) r)]

theorem one_missing (hr : 2 ≤ r) :
    1/9 ≤ chance (Real.log r)^r ∧ chance (Real.log r)^r ≤ 1/2 := by
  have hp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hx : 0 < (r:ℝ) := by linarith
  have h₁ : Real.exp (-(2/r)) ≤ chance (Real.log r) := by
    rw [chance,Real.exp_neg,Real.exp_neg,Real.exp_log hx,inv_le_iff_one_le_mul₀ (by positivity)]
    have hu : 0 ≤ 1-(r:ℝ)⁻¹ := by field_simp; linarith
    calc
      _ ≤ (2/(r:ℝ)+1) * (1-(r:ℝ)⁻¹) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hu
      _ = _ := mul_comm _ _
  have h₂ : chance (Real.log r) ≤ Real.exp (-(r:ℝ)⁻¹) := by
    rw [chance,Real.exp_neg,Real.exp_log hx]
    linarith [Real.add_one_le_exp (-(r:ℝ)⁻¹)]
  have hl := pow_le_pow_left₀ (Real.exp_pos _).le h₁ r
  have hu := pow_le_pow_left₀ ((Real.exp_pos _).le.trans h₁) h₂ r
  rw [←Real.exp_nat_mul,show (r:ℝ) * -(2/r) = -(1+1) by field_simp; ring,
    Real.exp_neg,Real.exp_add] at hl
  rw [←Real.exp_nat_mul,show (r:ℝ) * -(r:ℝ)⁻¹ = -1 by field_simp,Real.exp_neg] at hu
  constructor
  · refine le_trans ?_ hl
    have hh : Real.exp 1 * Real.exp 1 ≤ 9 := by
      nlinarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]
    simpa only [one_div] using (inv_le_inv₀ (by norm_num) (by positivity)).mpr hh
  · refine hu.trans ?_
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])



end
end Flagship.Containers.Routing
