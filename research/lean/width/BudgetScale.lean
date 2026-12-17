import Calibrated

/-!
# Capping the alphabet and choosing the pattern length
-/
namespace Flagship.Grouping
noncomputable section
variable {n k a p : ℕ} {x : ℝ}

def depth (n : ℕ) (x : ℝ) := 1+Real.log ((n:ℝ)/x)
def extra (n k a : ℕ) := Real.log (1+(min a (n^k):ℕ)/(n:ℝ))
def divisor (n k : ℕ) (x : ℝ) := 4*(k:ℝ)^2*depth n x
def length (n k a : ℕ) (x : ℝ) := ⌊extra n k a / divisor n k x⌋₊

theorem extra_nonneg (n k a : ℕ) : 0 ≤ extra n k a :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem depth_ge (hx : 1 ≤ x) (hxn : x ≤ n) : 1 ≤ depth n x :=
  le_add_of_nonneg_right (Real.log_nonneg ((one_le_div (zero_lt_one.trans_le hx)).mpr hxn))

theorem extra_cap (hn : 0 < n) (hk : 1 ≤ k) (a : ℕ) :
    extra n k a ≤ 1+((k:ℝ)-1)*Real.log n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by positivity
  have he : ((min a (n^k):ℕ):ℝ)/n ≤ (n:ℝ)^(k-1) := by
    rw [div_le_iff₀ hn₀,← pow_succ,Nat.sub_add_cancel hk]
    exact_mod_cast min_le_right a (n^k)
  have hh : 1+(min a (n^k):ℕ)/(n:ℝ) ≤ 2*(n:ℝ)^(k-1) := by
    linarith only [he,one_le_pow₀ (n:=k-1) hn']
  refine (Real.log_le_log (by positivity) hh).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_sub hk,Nat.cast_one]
  linarith only [Real.log_two_lt_d9]

theorem extra_split (hn : 0 < n) (hk : 1 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n) (a : ℕ) :
    extra n k a ≤ k*depth n x + k*Real.log x := by
  have hx' := zero_lt_one.trans_le hx
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hlog := Real.log_nonneg (hx.trans hxn)
  apply (extra_cap hn hk a).trans
  rw [depth,Real.log_div (by positivity) hx'.ne']
  linarith only [hk',hlog]

theorem rate_coeff (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n) :
    2+Real.log (ratio n k x) ≤ (k:ℝ)*depth n x := by
  have ht := depth_ge hx hxn
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [ratio,Real.log_pow,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  unfold depth at *
  linarith only [ht,hk']

theorem divisor_pos (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n) :
    0 < divisor n k x := by
  have hd := zero_lt_one.trans_le (depth_ge hx hxn)
  have hk' : 0 < k := by omega
  unfold divisor
  positivity

theorem length_le (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n) (a : ℕ) :
    divisor n k x * length n k a x ≤ extra n k a := by
  have hd := divisor_pos hk hx hxn
  rw [mul_comm]
  exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (extra_nonneg _ _ _) hd.le))

theorem length_ge (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n) (a : ℕ) :
    depth n x + extra n k a ≤
      (1+8*(k:ℝ)^2)*depth n x * (max 1 (length n k a x):ℕ) := by
  have hd := divisor_pos hk hx hxn
  have hl := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (extra n k a / divisor n k x))
  change extra n k a < ((length n k a x:ℝ)+1)*divisor n k x at hl
  have h₁ : (1:ℝ) ≤ (max 1 (length n k a x):ℕ) := by exact_mod_cast le_max_left _ _
  have h₂ : (length n k a x:ℝ) ≤ (max 1 (length n k a x):ℕ) := by exact_mod_cast le_max_right _ _
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add h₂ h₁) hd.le
  have h₄ := le_mul_of_one_le_right (zero_le_one.trans (depth_ge hx hxn)) h₁
  unfold divisor at hl h₃
  linarith only [hl,h₃,h₄]

end
end Flagship.Grouping
