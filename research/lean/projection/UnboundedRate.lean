import SparsePrice

/-!
# Refinement cost for unbounded projected clauses
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


def allowance (n : ℕ) (s : ℝ) := s + 1 + Real.log n

theorem allowance_one (hn : 0 < n) (hs : 0 ≤ s) : 1 ≤ allowance n s := by
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold allowance
  linarith only [hs,Real.log_nonneg ha]

theorem invert (hn : 0 < n) (hs : 0 ≤ s) (hr : 1 ≤ Scale.ratio n s) :
    n*(1+Real.log (level n s)) ≤ 2 * allowance n s * level n s := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have hs₁ : max 1 s ≤ allowance n s := by
    apply max_le (allowance_one hn hs)
    unfold allowance
    linarith only [Real.log_nonneg hn₁]
  have h := hr.trans (level_ge hr)
  have he := zero_lt_one.trans_le hr
  by_cases ht : (n:ℝ) ≤ Scale.ratio n s*(1+Real.log (Scale.ratio n s))
  · rw [level,min_eq_left ht]
    unfold allowance
    linarith only [mul_nonneg hp.le hs,mul_nonneg hp.le (Real.log_nonneg hn₁),hp]
  have hm : 0 < max 1 s := zero_lt_one.trans_le (le_max_left _ _)
  have hq : max 1 s*Scale.ratio n s = n := by rw [Scale.ratio,mul_div_cancel₀ _ hm.ne']
  have hl := Real.log_nonneg hr
  have ht' : Real.log (1+Real.log (Scale.ratio n s)) ≤ Real.log (Scale.ratio n s) := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+Real.log (Scale.ratio n s) by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs₁ (by norm_num : (0:ℝ) ≤ 2)) (zero_le_one.trans h))
  rw [level,min_eq_right (not_le.mp ht).le,Real.log_mul he.ne' (by positivity)]
  have h₁ := congrArg (fun y => 2*y*(1+Real.log (Scale.ratio n s))) hq
  linarith only [h₁,mul_le_mul_of_nonneg_left ht' hp.le,hp]

theorem tail_price (hn : 0 < n) (k a : ℕ) (hx : 1 ≤ x) :
    (((n+a)*2:ℕ):ℝ) * Real.log (1+x^k)/(lengthCut n k a x:ℝ) ≤
      n*(1+Real.log x)/(4*x) := by
  have ht := zero_lt_one.trans_le hx
  have hp := Real.log_nonneg hx
  have hw : 0 < (lengthCut n k a x:ℝ) := by exact_mod_cast length_pos hn k a hx
  have hl : Real.log (1+x^k) ≤ (k+1:ℝ)*(1+Real.log x) := by
    have h := Real.log_le_log (by positivity : 0 < 1+x^k)
      (show 1+x^k ≤ 2*x^k by linarith only [one_le_pow₀ (n:=k) hx])
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
    linarith only [h,hp,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) k]
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp
    (Nat.le_ceil (enlargement k*x*(n+a:ℝ)/n))
  change enlargement k*x*(n+a:ℝ) ≤ lengthCut n k a x * (n:ℝ) at he
  rw [div_le_div_iff₀ hw (by positivity)]
  push_cast
  unfold enlargement at he
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+Real.log x),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 8*((n:ℝ)+a)*x)]

theorem head_price (hk : 2 ≤ k) (hn : 0 < n) (hx : 1 ≤ x)
    (hd : δ ≤ 1/4) (hc : inexpensive n k a p x δ) :
    (p:ℝ)/x^k ≤ n*(1+Real.log x)/(4*x) := by
  have ht := zero_lt_one.trans_le hx
  have hh : 4*p ≤ (n:ℝ)*x^(k-2) := by
    linarith only [hc.size hn,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ n*x^(k-2))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : x^(k-2) * x ≤ x^k := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hx (by omega)
  linarith only [mul_le_mul_of_nonneg_right hh ht.le,
    mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg (by positivity : 0 ≤ (n:ℝ)*x^k) (Real.log_nonneg hx)]

theorem leaves (hk : 2 ≤ k) (hn : 0 < n) (hs : 0 ≤ s)
    (hr : 1 ≤ Scale.ratio n s) (hd : δ ≤ 1/4) (hc : inexpensive n k a p (level n s) δ) :
    potential (level n s ^ k) (lengthCut n k a (level n s)) p ((n+a)*2) ≤
      Real.exp (allowance n s) := by
  have hx := hr.trans (level_ge hr)
  have hp := zero_lt_one.trans_le hx
  unfold potential
  rw [Real.exp_le_exp]
  refine (add_le_add (head_price hk hn hx hd hc) (tail_price hn k a hx)).trans ?_
  rw [← add_div,div_le_iff₀ (by positivity)]
  linarith only [invert hn hs hr]

end
end Robust.Wide
