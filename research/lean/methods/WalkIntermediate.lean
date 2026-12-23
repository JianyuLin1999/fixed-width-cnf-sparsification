import WalkLarge

/-!
# Prices between the exponential and polynomial windows
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Middle
variable {j : ℕ}

def width (m r : ℕ) := log (m / gap m r)

theorem key (hm : 0 < m) (hg : 0 < gap m r) :
    exp (width m r) * gap m r = m := by
  rw [width,exp_log (by positivity),div_mul_cancel₀ _ hg.ne']

theorem width_lower (hm : 0 < m) (hr : 0 < r) (hg : 0 < gap m r)
    (hw : 1 ≤ width m r) :
    (gap m r - gap m r / width m r - log 2) / (width m r + log (width m r))
      ≤ threshold m r := by
  have hp := zero_lt_one.trans_le hw
  have ht : 0 < width m r + log (width m r) := add_pos_of_pos_of_nonneg hp (log_nonneg hw)
  have he : (m:ℝ) * exp (-(width m r + log (width m r))) = gap m r / width m r := by
    rw [exp_neg,exp_add,exp_log hp,←div_eq_mul_inv,div_eq_div_iff
      (by positivity) hp.ne']
    linarith only [congrArg (fun x : ℝ => x*width m r) (key hm hg)]
  rcases le_or_gt ((gap m r - gap m r / width m r - log 2) /
    (width m r + log (width m r))) 0 with hx|hx
  · exact hx.trans (nonnegative hm hr)
  apply price_floor hm hr hx ht
  rw [he,div_mul_cancel₀ _ ht.ne']
  linarith

theorem abundant (hm : 0 < m) (hr : 0 < r) (hg : 0 < gap m r)
    (hc : gap m r ≤ m) (hj : 2*(j:ℝ) ≤ gap m r)
    (hs : gap m r + 2*log m ≤ j * width m r) :
    2*log m ≤ r * rare m j := by
  have hj' : 2*j ≤ m := by exact_mod_cast hj.trans hc
  have hf : (j.factorial:ℝ) ≤ (j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
  have hd : Gates.divisor j ≤ gap m r ^ j := by
    refine (mul_le_mul_of_nonneg_left hf (show 0 ≤ (2:ℝ)^j by positivity)).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hj j
  have he : exp (j * width m r) * Gates.divisor j ≤ (m:ℝ)^j := by
    refine (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans_eq ?_
    rw [exp_nat_mul,←mul_pow,key hm hg]
  have hh := (exp_le_exp.mpr (show 2*log m ≤ j * width m r - gap m r by linarith))
  have hl : exp (2*log m) * Gates.divisor j ≤ exp (j * log m - gap m r) := by
    refine (mul_le_mul_of_nonneg_right hh (Gates.divisor_pos _).le).trans ?_
    rw [exp_sub,exp_sub,div_mul_eq_mul_div,exp_nat_mul (log m),exp_log (by positivity : (0:ℝ) < m)]
    exact div_le_div_of_nonneg_right he (exp_pos _).le
  have ht := hl.trans (Single.lower_mass hm hr hj')
  rw [mul_comm (exp _)] at ht
  exact (show 2*log m ≤ exp (2*log m) by linarith only [add_one_le_exp (2*log m)]).trans
    (le_of_mul_le_mul_left ht (Gates.divisor_pos _))

end Middle

end
end Flagship.Containers.Routing.Half.Walk
