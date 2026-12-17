import BudgetScale

/-!
# Verifying both constraints on the library
-/
namespace Flagship.Grouping
noncomputable section
variable {n k a p : ℕ} {x : ℝ}

theorem room (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n) (hp : 0 < p)
    (hs : divisor n k x*p ≤ extra n k a) :
    1 ≤ k*depth n x*p ∧ depth n x ≤ k*depth n x*p ∧
      4*k*(k*depth n x*p) ≤ extra n k a := by
  have hd := depth_ge hx hxn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h := (le_mul_of_one_le_left (zero_le_one.trans hd) hk').trans
    (le_mul_of_one_le_right (by have := zero_le_one.trans hd; positivity) hp')
  refine ⟨hd.trans h,h,?_⟩
  rwa [show 4*(k:ℝ)*(k*depth n x*p)=divisor n k x*p by unfold divisor; ring]

theorem fits_x (hk : 2 ≤ k) (hn : 0 < n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hp : 0 < p) (hs : divisor n k x*p ≤ extra n k a) :
    rate n k p x ≤ x := by
  obtain ⟨_,hd,hr⟩ := room hk hx hxn hp hs
  have htr := hr.trans (extra_split hn (by omega : 1 ≤ k) hx hxn a)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold rate
  apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le hx)).mp
  rw [Real.log_exp]
  refine (mul_le_mul_of_nonneg_right (rate_coeff hk hx hxn) (by positivity : (0:ℝ) ≤ p)).trans ?_
  apply le_of_mul_le_mul_left _ hk'
  have hd₀ := zero_le_one.trans (depth_ge hx hxn)
  linarith only [htr,mul_le_mul_of_nonneg_left hd hk'.le,mul_nonneg hk'.le hd₀]

theorem fits_aux (hk : 2 ≤ k) (hn : 0 < n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hp : 0 < p) (hs : divisor n k x*p ≤ extra n k a) :
    3*(n:ℝ)*rate n k p x ≤ a := by
  obtain ⟨hf,_,hr⟩ := room hk hx hxn hp hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs₀ : (2+Real.log (ratio n k x))*p + Real.log 4 ≤ extra n k a := by
    apply le_trans _ hr
    have h₄ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    have h₅ := mul_le_mul_of_nonneg_right (rate_coeff hk hx hxn) (Nat.cast_nonneg (α:=ℝ) p)
    linarith only [h₄,h₅,hf,le_mul_of_one_le_left (zero_le_one.trans hf) hk']
  have he := Real.exp_le_exp.mpr hs₀
  rw [Real.exp_add,Real.exp_log (by norm_num),extra,Real.exp_log (by positivity)] at he
  have hh : 1 ≤ rate n k p x := by
    unfold rate
    apply Real.one_le_exp
    have ht := Real.log_nonneg (ratio_ge hx hxn k)
    positivity
  change rate n k p x*4 ≤ _ at he
  have ha : 3*rate n k p x ≤ (min a (n^k):ℕ)/(n:ℝ) := by linarith only [he,hh]
  rw [mul_right_comm]
  exact ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mp ha).trans (by exact_mod_cast min_le_left _ _)

end
end Flagship.Grouping
