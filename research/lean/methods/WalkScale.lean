import WalkPower
import WalkEdge

/-!
# The polynomial distance below the empty-row scale
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

def gap (m r : ℕ) := (m:ℝ)*log 2 - log r

def level (m r : ℕ) := gap m r / log m

theorem vacancies (m : ℕ) (hr : 0 < r) :
    exp (-gap m r) = r*zero m := by
  rw [gap,neg_sub,exp_sub,exp_log (by positivity : 0 < (r:ℝ)),exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 2),zero,mul_one_div]

theorem levels (hm : 1 < m) (r : ℕ) :
    level m r * log m = gap m r :=
  div_mul_cancel₀ _ (log_pos (show (1:ℝ) < m by exact_mod_cast hm)).ne'

theorem price_floor (hm : 0 < m) (hr : 0 < r) (hx : 0 < x) (ht : 0 < t)
    (hg : x*t + m*exp (-t) + log 2 ≤ gap m r) :
    x ≤ threshold m r := by
  refine le_csSup ⟨relaxed m r 1,fun z hz => upper hm hr (by norm_num) z (test hr hz)⟩
    (Or.inr ⟨hx,?_⟩)
  intro U _ _ J hj q hq
  have hp := zero_lt_one.trans_le hq
  have ha : 0 < t*x/q := by positivity
  refine sample hj hm ha hq (by positivity) ?_
  have he : (fun j : ℕ => exp (t*x/q * (q-q/x*j))) =
      (fun j : ℕ => exp (x*t+j*(-t))) := by
    funext j
    congr 1
    field_simp
    ring
  rw [he,trial_transform,div_pow,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀
    (by positivity : (0:ℝ) < 2^m) (by norm_num : (0:ℝ) < 2),one_mul]
  have hl : (1+exp (-t))^m ≤ (exp (exp (-t)))^m :=
    pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (exp (-t))]) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (exp_pos _).le) (Nat.cast_nonneg _)) (by norm_num)).trans ?_
  have hd : log r + (x*t+m*exp (-t)) + log 2 ≤ (m:ℝ)*log 2 := by
    unfold gap at hg
    linarith only [hg]
  have he' := exp_le_exp.mpr hd
  rw [exp_add,exp_add,exp_add,exp_log (by positivity : (0:ℝ) < r),
    exp_log (by norm_num : (0:ℝ) < 2),exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)] at he'
  exact he'

theorem level_floor (hm : 1 < m) (hr : 0 < r) :
    level m r - (1+log 2)/log m ≤ threshold m r := by
  have hp := log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  have h₀ : 0 < m := by omega
  rcases le_or_gt (level m r - (1+log 2)/log m) 0 with h|h
  · exact h.trans (nonnegative h₀ hr)
  refine price_floor h₀ hr h hp ?_
  rw [sub_mul,levels hm,div_mul_cancel₀ _ hp.ne',exp_neg,exp_log (by positivity : (0:ℝ) < m),
    mul_inv_cancel₀ (by positivity : (m:ℝ) ≠ 0)]
  linarith

end
end Flagship.Containers.Routing.Half.Walk
