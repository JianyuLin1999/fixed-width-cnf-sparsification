import WalkStairs

/-!
# The probability of retaining every row of a single edge
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

def vacancy (m r : ℕ) := (r:ℝ)*zero m

theorem vacancy_nn (m r : ℕ) : 0 ≤ vacancy m r :=
  mul_nonneg (Nat.cast_nonneg _) (zero_pos _).le

theorem vacancy_pos (m : ℕ) (hr : 0 < r) : 0 < vacancy m r :=
  mul_pos (by positivity) (zero_pos _)

theorem live_le (hm : 0 < m) (r : ℕ) : survival m r ≤ 1 :=
  pow_le_one₀ (by linarith [zero_le hm]) (sub_le_self _ (zero_pos m).le)

theorem live_bounds (hm : 0 < m) (r : ℕ) :
    exp (-(vacancy m r / (1-zero m))) ≤ survival m r ∧
    survival m r ≤ exp (-vacancy m r) := by
  have hs : 0 < 1-zero m := by linarith [zero_le hm]
  have hl : exp (-(zero m / (1-zero m))) ≤ 1-zero m := by
    apply (le_log_iff_exp_le hs).mp
    have h := log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [log_inv] at h
    have he : (1-zero m)⁻¹ - 1 = zero m/(1-zero m) := by field_simp;ring
    linarith only [h,he]
  unfold vacancy survival
  rw [mul_div_assoc,←mul_neg,exp_nat_mul,←mul_neg,exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (exp_pos _).le hl _,
    pow_le_pow_left₀ hs.le (by linarith only [add_one_le_exp (-zero m)]) _⟩

theorem near_single (hm : 0 < m) (hr : 0 < r) :
    survival m r ≤ capacity m r ∧ capacity m r ≤
      survival m r * (1 + m * exp (-(m*vacancy m r))) := by
  obtain ⟨hl,hu⟩ := Single.live hm hr
  refine ⟨hl,hu.trans ?_⟩
  have hd : 0 ≤ 1-(1+m)*zero m := by
    rw [←rare_one]
    exact sub_nonneg.mpr (rare_bounds _ _).2
  have hh : 1-(1+m)*zero m ≤ (1-zero m) * exp (-(m*zero m)) := by
    have hz := zero_pos m
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(m*zero m)))
      (show 0 ≤ 1-zero m by linarith [zero_le hm])
    linarith only [he,show 0 ≤ m*zero m^2 by positivity]
  have h := pow_le_pow_left₀ hd hh r
  rw [mul_pow,←exp_nat_mul,show (r:ℝ)*(-(m*zero m)) = -(m*vacancy m r) by unfold vacancy;ring] at h
  unfold survival
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]

end
end Flagship.Containers.Routing.Half.Walk
