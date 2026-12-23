import WalkCritical

/-!
# Logarithmic bounds beyond the empty-row window
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

theorem moderate (hm : 1 ≤ log m) (hv : 1 ≤ vacancy m r) :
    2*intensityCost m r ≤ 16*(log m)*vacancy m r := by
  have hp : 0 < (m:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg m)
    norm_num [hz] at hm
  have hq := vacancy_nn m r
  rw [intensityCost,log_mul (by positivity) (by positivity),log_mul (by norm_num) hp.ne']
  have hx := log_le_sub_one_of_pos (show 0 < 1+vacancy m r by positivity)
  have hh : log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  nlinarith

theorem high_bounds (hm : 0 < m) (hr : 0 < r)
    (hl : 1 ≤ log m) (hv : 1 ≤ vacancy m r)
    (h₁ : threshold m r ≤ x) (h₂ : x ≤ capacity m r) :
    1-log 2 / vacancy m r ≤ -log x / vacancy m r ∧
    -log x / vacancy m r ≤ 1/(1-zero m) +
      (log 16 + log (log m) + log (vacancy m r)) / vacancy m r := by
  have hv' := vacancy_pos m hr
  have hx := (positive hm hr).trans_le h₁
  obtain ⟨hlo,-,hhi⟩ := bracket hm hr
  have hh : m * exp (-(m * vacancy m r)) ≤ 1 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [add_one_le_exp ((m:ℝ) * vacancy m r),
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) m)]
  have hs := (log_le_log hx ((h₂.trans hhi).trans
    (mul_le_mul_of_nonneg_left (show 1 + m * exp (-(m*vacancy m r)) ≤ 2 by linarith)
      (exp_pos _).le)))
  rw [log_mul (exp_pos _).ne' (by norm_num),log_exp] at hs
  have hi := cost_ge hm r
  have hp : 0 < log m := zero_lt_one.trans_le hl
  have hb := log_le_log (show 0 < exp (-(vacancy m r / (1-zero m))) /
    (2 * intensityCost m r) by positivity) (hlo.trans h₁)
  rw [log_div (exp_pos _).ne' (by positivity),log_exp] at hb
  have hd := log_le_log (show 0 < 2*intensityCost m r by positivity) (moderate hl hv)
  rw [log_mul (by positivity) hv'.ne',log_mul (by norm_num) hp.ne'] at hd
  constructor
  · rw [show 1-log 2 / vacancy m r = (vacancy m r - log 2)/vacancy m r by field_simp]
    exact div_le_div_of_nonneg_right (by linarith only [hs]) hv'.le
  rw [div_le_iff₀ hv',add_mul,div_mul_cancel₀ _ hv'.ne',one_div,inv_mul_eq_div]
  linarith only [hb,hd]

end
end Flagship.Containers.Routing.Half.Walk
