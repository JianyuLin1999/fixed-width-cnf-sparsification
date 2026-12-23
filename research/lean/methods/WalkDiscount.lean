import WalkSurvival

/-!
# Second thinning with only a factor of two loss in all-row survival
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

def intensityCost (m r : ℕ) := log (8*m*(1+vacancy m r))

theorem cost_ge (hm : 0 < m) (r : ℕ) : 1 ≤ intensityCost m r := by
  have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh : exp 1 ≤ 8*m*(1+vacancy m r) := by
    linarith only [hl,exp_one_lt_three,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (vacancy_nn m r)]
  exact (le_log_iff_exp_le ((exp_pos _).trans_le hh)).mpr hh

def extra (m r : ℕ) := 1 / (8*(1+vacancy m r))

theorem extra_bounds (m r : ℕ) : 0 < extra m r ∧ extra m r ≤ 1/8 := by
  have hp := vacancy_nn m r
  exact ⟨by unfold extra;positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem off_upper (hm : 0 < m) (r : ℕ) :
    off m (intensityCost m r) ≤ zero m * (1+2*extra m r) := by
  have hn := vacancy_nn m r
  have he : m * exp (-intensityCost m r) = extra m r := by
    rw [intensityCost,exp_neg,exp_log (by positivity : 0 < 8*m*(1+vacancy m r)),extra]
    field_simp
  have h := pow_le_pow_left₀ (show 0 ≤ 1+exp (-intensityCost m r) by positivity)
    (show 1+exp (-intensityCost m r) ≤ exp (exp (-intensityCost m r)) by
      linarith [add_one_le_exp (exp (-intensityCost m r))]) m
  rw [←exp_nat_mul,he] at h
  obtain ⟨h₁,h₂⟩ := extra_bounds m r
  have ht := h.trans (exp_bound_div_one_sub_of_interval h₁.le (by linarith))
  rw [off,div_pow,zero,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine ht.trans ((div_le_iff₀ (by linarith : 0 < 1-extra m r)).mpr ?_)
  nlinarith

theorem all_live_lower (hm : 0 < m) (r : ℕ) :
    survival m r / 2 ≤ allLive m r (intensityCost m r) := by
  have hp := zero_pos m
  have hs := zero_le hm
  obtain ⟨h₁,h₂⟩ := extra_bounds m r
  have h₃ : 4*zero m*extra m r ≤ 1 := by nlinarith
  have h₄ : (1-zero m)*(1-4*zero m*extra m r) ≤ 1-off m (intensityCost m r) := by
    linarith only [off_upper hm r,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ zero m*extra m r by positivity)]
  have hh := pow_le_pow_left₀ (mul_nonneg (by linarith) (sub_nonneg.mpr h₃)) h₄ r
  rw [mul_pow] at hh
  refine le_trans ?_ hh
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (survive_pos hm r).le
  have hh' : 1-(r:ℝ)*(4*zero m*extra m r) ≤ (1-4*zero m*extra m r)^r := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow
      (show -2 ≤ -(4*zero m*extra m r) by linarith) r
  refine le_trans ?_ hh'
  have hn := vacancy_nn m r
  have hx : (r:ℝ)*(4*zero m*extra m r) = vacancy m r / (2*(1+vacancy m r)) := by
    rw [extra,show (r:ℝ)*(4*zero m*(1/(8*(1+vacancy m r)))) =
      (r*zero m)/(2*(1+vacancy m r)) by field_simp;ring]
    rfl
  rw [hx]
  linarith only [show vacancy m r / (2*(1+vacancy m r)) ≤ 1/2 by
    rw [div_le_iff₀ (by positivity)]; linarith]

end
end Flagship.Containers.Routing.Half.Walk
