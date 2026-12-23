import WalkZero

/-!
# A second thinning with a vanishing loss in the empty-row probability
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

def perRow (m : ℕ) := zero m * exp (1/log m)
def late (m : ℕ) := log m + log (log m)
def reserve (a : ℝ) := -log (1-exp (-a))
def corrected (m r : ℕ) := (r:ℝ)*perRow m/(1-perRow m)

theorem reserve_pos (ha : 0 < a) : 0 < reserve a := by
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  exact neg_pos.mpr (Real.log_neg hp (by linarith only [exp_pos (-a)]))

theorem per_upper (hm : 1 < m) : off m (late m) ≤ perRow m := by
  have hp : (0:ℝ) < m := by positivity
  have hh : 0 < log m := log_pos (by exact_mod_cast hm)
  have ha : m * exp (-late m) = 1/log m := by
    rw [late,exp_neg,exp_add,exp_log hp,exp_log hh]
    field_simp
  have h := pow_le_pow_left₀ (show 0 ≤ 1+exp (-late m) by positivity)
    (show 1+exp (-late m) ≤ exp (exp (-late m)) by
      linarith [add_one_le_exp (exp (-late m))]) m
  rw [←exp_nat_mul,ha] at h
  rw [off,div_pow,perRow,zero,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem live_saved (hm : 1 < m) (r : ℕ) (hp : perRow m < 1) :
    exp (-corrected m r) ≤ allLive m r (late m) := by
  have hs := sub_pos.mpr hp
  have hl : exp (-(perRow m / (1-perRow m))) ≤ 1-perRow m := by
    apply (le_log_iff_exp_le hs).mp
    have h := log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [log_inv] at h
    have he : (1-perRow m)⁻¹ - 1 = perRow m/(1-perRow m) := by field_simp;ring
    linarith only [h,he]
  rw [corrected,mul_div_assoc,←mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (hl.trans (sub_le_sub_left (per_upper hm) _)) r

theorem lower_boundary (hm : 1 < m) (hr : 0 < r)
    (hp : perRow m < 1) (ha : 0 < late m)
    (hx : reserve (corrected m r) ≤ late m) :
    reserve (corrected m r)/late m ≤ threshold m r := by
  have ht := zero_pos m
  have hh : 0 < corrected m r :=
    div_pos (mul_pos (by positivity) (mul_pos ht (exp_pos _))) (sub_pos.mpr hp)
  refine salvage (by omega) hr ha (div_pos (reserve_pos hh) ha) ((div_le_one ha).mpr hx) ?_
  rw [mul_div_cancel₀ _ ha.ne',reserve,neg_neg,
    exp_log (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hh)))]
  exact sub_le_sub_left (live_saved hm r hp) _

end
end Flagship.Containers.Routing.Half.Walk
