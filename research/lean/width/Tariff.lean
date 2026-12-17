import BudgetDictionary

/-!
# Exact accounting for the alphabet of all projected formulas

The free parameter δ amortizes δ·P nats over an unordered set of
clauses, including the cases of zero or very few clauses.
-/
namespace Flagship.Grouping
open Finset Projected
noncomputable section
variable {n k w p a : ℕ} {x δ : ℝ}

def fee (w : ℕ) (δ : ℝ) := Real.log (alphabet w/δ)

def tariff (n k w a : ℕ) (x δ : ℝ) :=
  fee w δ + ((w-k:ℕ):ℝ)*Real.log n + Real.log (ratio n k x) + w*extra n k a

theorem alphabet_ge (w : ℕ) : 1 ≤ alphabet w :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
    (one_le_pow₀ (by norm_num))

theorem fee_ge (hd : 0 < δ) (hd' : δ ≤ 1) (w : ℕ) : 0 ≤ fee w δ :=
  Real.log_nonneg ((one_le_div hd).mpr (hd'.trans (alphabet_ge w)))

theorem tariff_ge (hn : 0 < n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (k w a : ℕ) :
    0 ≤ tariff n k w a x δ := by
  have ht := fee_ge hd hd' w
  have hr := Real.log_nonneg (ratio_ge hx hxn k)
  have he := extra_nonneg n k a
  have hl := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  unfold tariff
  positivity

theorem tariff_identity (hn : 0 < n) (hk : 1 ≤ k) (hw : k ≤ w)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hd : 0 < δ) (a : ℕ) :
    δ * cost n k x * Real.exp (tariff n k w a x δ) =
    alphabet w * ((n:ℝ)+(min a (n^k):ℕ))^w := by
  have h₁ := zero_lt_one.trans_le (alphabet_ge w)
  have h₂ := zero_lt_one.trans_le (ratio_ge hx hxn k)
  have h₃ : (0:ℝ) < n := by positivity
  have h₄ : (n:ℝ)+(min a (n^k):ℕ) = n*(1+(min a (n^k):ℕ)/(n:ℝ)) := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ h₃.ne']
  rw [tariff,fee,extra,Real.exp_add,Real.exp_add,Real.exp_add,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log h₃,Real.exp_log h₂,
    Real.exp_log (div_pos h₁ hd),Real.exp_log (by positivity),h₄,mul_pow]
  calc
    _ = alphabet w * ((ratio n k x * cost n k x)*(n:ℝ)^(w-k)) *
        (1+(min a (n^k):ℕ)/(n:ℝ))^w := by field_simp
    _ = _ := by rw [ratio_cost hx hk,← pow_add,Nat.add_sub_of_le hw,mul_assoc]

theorem tariff_covers (hn : 0 < n) (hk : 1 ≤ k) (hw : k ≤ w) (hp : p ≤ n^k)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hd : 0 < δ) (a : ℕ) :
    (B ((n+min a (p-1))*2) w:ℝ) ≤ δ*cost n k x * Real.exp (tariff n k w a x δ) := by
  rw [tariff_identity hn hk hw hx hxn hd]
  refine (signed_bound (by omega : 0 < n+min a (p-1)) w).trans ?_
  rw [Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (alphabet_ge _))
  exact pow_le_pow_left₀ (by positivity) (by gcongr; omega) _

end
end Flagship.Grouping
