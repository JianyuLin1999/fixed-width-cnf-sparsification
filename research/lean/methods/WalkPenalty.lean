import WalkUniformBound

/-!
# Comparing the cost of closing the blocks to the distance from the transition
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Gates
variable {j : ℕ}

def penalty (m r : ℕ) := max (gap m r) 0 + 3

theorem load_pos (hr : 0 < r) (hk : 0 < k) : 0 < load m r k := by
  have hp := zero_pos m
  unfold load
  positivity

theorem tax_pos (ha : 0 < a) : 0 < tax a := by
  have hp : 0 < 1 - exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold tax
  linarith only [log_nonpos hp.le (show 1-exp (-a) ≤ 1 by linarith [exp_pos (-a)])]

theorem below_tax (ha : 0 < a) (hx : 0 < x) (hx' : x ≤ 1) (hl : x ≤ 3*a) :
    tax a ≤ 1-log (x/4) := by
  have he : exp (-a)*(1+a) ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos a),mul_one]
    linarith [Real.add_one_le_exp a]
  refine sub_le_sub_left (Real.log_le_log (by positivity) ?_) _
  refine le_of_mul_le_mul_right ?_ (show 0 < 1+a by positivity)
  nlinarith only [he,hl,mul_le_mul_of_nonneg_right hx' ha.le]

theorem estimate (hl : 8 ≤ log m) (hr : 0 < r) :
    expense m r ≤ penalty m r := by
  let k := labels (log m)
  have hk : 0 < k := (labels_bound hl).1
  have hx := Real.exp_pos (-max (gap m r) 0)
  have hx' := exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right (gap m r) 0))
  have hh : exp (-max (gap m r) 0) ≤ 3*load m r k := by
    refine (exp_le_exp.mpr (neg_le_neg (le_max_left _ _))).trans ?_
    have hi : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hv : 1 ≤ 3*((k:ℝ)/(k+2)) := by
      rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith
    rw [load,←mul_assoc,vacancies m hr]
    exact le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (zero_pos _).le) hv
  refine (below_tax (load_pos hr hk) hx hx' hh).trans ?_
  rw [Real.log_div hx.ne' (by norm_num),log_exp,penalty,
    show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num
  linarith [log_two_lt_d9]

end Gates

end
end Flagship.Containers.Routing.Half.Walk
