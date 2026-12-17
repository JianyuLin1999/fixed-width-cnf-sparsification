import HalfTicket

/-!
# An explicit lower bound for the constant in the dyadic hypothesis alone
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

theorem penalty_small (hr : 0 < r) (hm : (10:ℝ)^14 ≤ m) (hu : (m:ℝ) ≤ 1882 * log r + 1) :
    penalty m r 0.03258 ≤ 0.000001 := by
  have hs : √(m:ℝ) ≤ m/10000000 := by
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) m)]
  have h : 2000000 ≤ log r - (m*rate 0.03258+2*0.03258*√m) := by
    linarith [mul_le_mul_of_nonneg_left (rate_bound 0.03258) (Nat.cast_nonneg (α:=ℝ) m)]
  have hh := exp_le_exp.mpr h
  rw [sub_eq_add_neg,exp_add,exp_log (by positivity : (0:ℝ) < r)] at hh
  have hl : 1000000 ≤ r*((1/2:ℝ)*exp (-(m*rate 0.03258+2*0.03258*√m))) := by
    linarith [add_one_le_exp 2000000]
  rw [penalty,exp_neg,←one_div]
  apply le_trans (b:=(1:ℝ)/1000000) _ (by norm_num)
  apply one_div_le_one_div_of_le (by norm_num)
  exact hl.trans (by linarith [add_one_le_exp ((r:ℝ)*(1/2*exp (-(m*rate 0.03258+2*0.03258*√m))))])

theorem incompatible (hr : 0 < r) (hm : (10:ℝ)^14 ≤ m) (hu : (m:ℝ) ≤ 1882 * log r + 1) :
    capacity m r ≤ 0.96745*m/2 := by
  have hs : √(m:ℝ) ≤ m/10000000 := by
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) m)]
  have h₁ := tanh_lower (by norm_num : (0:ℝ) ≤ 0.03258)
  have h₂ := tanh_lt_one 0.03258
  have h₃ : (m:ℝ)*tanh 0.03258/2*penalty m r 0.03258 ≤ m/2*0.000001 :=
    mul_le_mul (by nlinarith) (penalty_small hr hm hu) (exp_pos _).le (by positivity)
  have h₀ : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  refine (price_upper h₀ hr (by norm_num : (0:ℝ) < 0.03258)).trans ?_
  unfold relaxed slack
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)]

/-- A restriction on the sufficient condition, not a claim about either conjecture. -/
theorem obstruction (hr : 1 < r) (hs : (10:ℝ)^14 ≤ 1882 * log r) (hK : 0 < K)
    (h : Step (Fin r × Fin ⌈1882 * log r⌉₊) r K) :
    16*log r < K := by
  let m := ⌈1882 * log r⌉₊
  have hm : (10:ℝ)^14 ≤ m := hs.trans (Nat.le_ceil _)
  have hl : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have hu : (m:ℝ) ≤ 1882 * log r + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  by_contra! hn
  exact (required hl (by omega : 0 < r) hK hn (Nat.le_ceil _) h).not_ge
    (incompatible (by omega) hm hu)

end
end Flagship.Containers.Routing.Half
