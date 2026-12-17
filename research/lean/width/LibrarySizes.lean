import PatternBound

/-!
# Accounting for patterns and partially filled cells
-/
namespace Flagship.Grouping
open Finset Projected
noncomputable section
variable {p n u k a m : ℕ} {γ x : ℝ}

def cost (n k : ℕ) (x : ℝ) := (n:ℝ)*x^(k-1)
def ratio (n k : ℕ) (x : ℝ) := ((n:ℝ)/x)^(k-1)
def overhead (k : ℕ) : ℝ := 9 + 3*k*2^(k-1)

theorem ratio_ge (hx : 1 ≤ x) (hxn : x ≤ n) (k : ℕ) : 1 ≤ ratio n k x :=
  one_le_pow₀ ((one_le_div (zero_lt_one.trans_le hx)).mpr hxn)

theorem ratio_cost (hx : 1 ≤ x) (hk : 1 ≤ k) (n : ℕ) :
    ratio n k x * cost n k x = (n:ℝ)^k := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  rw [ratio,cost,mul_left_comm,← mul_pow,div_mul_cancel₀ _ hx'.ne',
    ← pow_succ',Nat.sub_add_cancel hk]

theorem round_groups (hg : 1 ≤ γ) (hp : 0 < p)
    (hn : Real.exp ((2+Real.log γ)*p) ≤ n) :
    (groups n ⌈γ*p⌉₊:ℝ)*p*γ ≤ 3*n := by
  have hu : ⌈γ*p⌉₊ ≤ n := Nat.ceil_le.mpr ((linear_le_rate hg hp).trans hn)
  have hg' : 0 < γ := zero_lt_one.trans_le hg
  have ht : groups n ⌈γ*p⌉₊ * ⌈γ*p⌉₊ ≤ 3*n :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  rw [mul_assoc,mul_comm (p:ℝ)]
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans (by exact_mod_cast ht)

theorem definitions_bound (hg : 1 ≤ γ) (hp : 0 < p)
    (hn : Real.exp ((2+Real.log γ)*p) ≤ n) :
    (p:ℝ) * helpers n ⌈γ*p⌉₊ p ≤ 3*n*Real.exp ((2+Real.log γ)*p) := by
  have hs := round_groups hg hp hn
  have h : (groups n ⌈γ*p⌉₊:ℝ)*p ≤ 3*n :=
    le_trans (le_mul_of_one_le_right (by positivity) hg) hs
  rw [helpers,Nat.cast_mul,← mul_assoc,mul_comm (p:ℝ)]
  exact mul_le_mul h (pattern_rate hg hp) (by positivity) (by positivity)

theorem columns_bound (hk : 1 ≤ k) (hn : 0 < n) :
    (B (n*2) (k-1):ℝ) ≤ k * (n*2:ℝ)^(k-1) := by
  have h := Typical.Coding.alphabet (n*2) (k-1) (by omega)
  rw [Nat.sub_add_cancel hk] at h
  exact_mod_cast h

theorem copies_bound (hk : 1 ≤ k) (hn : 0 < n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hg : (groups n u:ℝ)*p*ratio n k x ≤ 3*n) :
    (groups n u:ℝ) * B (n*2) (k-1) * p ≤ 3*k*2^(k-1)*cost n k x := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (ratio_ge hx hxn k))
  calc
    _ = ((groups n u:ℝ)*p*ratio n k x) * B (n*2) (k-1) := by ring
    _ ≤ (3*n:ℝ)*(k*(n*2:ℝ)^(k-1)) :=
      mul_le_mul hg (columns_bound hk hn) (by positivity) (by positivity)
    _ = (3*k*2^(k-1):ℝ)*(n:ℝ)^k := by
      rw [mul_pow,show (n:ℝ)^k=(n:ℝ)^(k-1)*n from
        by rw [← pow_succ,Nat.sub_add_cancel hk]]
      ring
    _ = _ := by rw [mul_left_comm (ratio n k x),ratio_cost hx hk]

theorem usage (hk : 1 ≤ k) (hn : 0 < n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hg : (groups n u:ℝ)*p*ratio n k x ≤ 3*n) (m : ℕ) :
    (p:ℝ) * uses n m k u p ≤ m + 3*k*2^(k-1)*cost n k x := by
  have hb : p*uses n m k u p ≤ m + groups n u*B (n*2) (k-1)*p := by
    rw [mul_comm,uses]
    exact (Nat.div_mul_le_self _ _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  have hb' := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast only [Nat.cast_mul,Nat.cast_add] at hb'
  exact hb'.trans (add_le_add_right (copies_bound hk hn hx hxn hg) _)

end
end Flagship.Grouping
