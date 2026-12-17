import Tariff

/-!
# From a bound on the set of possible pieces to a clause tradeoff
-/
namespace Flagship.Grouping
open Finset Projected
noncomputable section
variable {X : Type} [Fintype X] {n k w p a : ℕ} {x δ : ℝ}

theorem book_bound (hn : 0 < Fintype.card X) (hk : 1 ≤ k) (hw : k ≤ w)
    (hp : p ≤ Fintype.card X^k) (hx : 1 ≤ x) (hxn : x ≤ Fintype.card X)
    (hd : 0 < δ) (hd' : δ ≤ 1) (a : ℕ) :
    ((book X a w p).card:ℝ) ≤ Real.exp (δ*cost (Fintype.card X) k x +
        p*tariff (Fintype.card X) k w a x δ) := by
  apply (Nat.cast_le.mpr (book_card X a w p)).trans
  have he := Real.one_le_exp (tariff_ge hn hx hxn hd hd' k w a)
  simpa only [Real.log_exp] using (tilted he (tariff_covers hn hk hw hp hx hxn hd a) p)

theorem fixed_tariff (hk : 1 ≤ k) (n a : ℕ) (x δ : ℝ) :
    tariff n k k a x δ =
      fee k δ + ((k:ℝ)-1)*(depth n x - 1) + k*extra n k a := by
  rw [tariff,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,ratio,Real.log_pow,
    Nat.cast_sub hk,Nat.cast_one,depth]
  ring

theorem fixed_upper (hk : 1 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (a : ℕ) :
    tariff n k k a x δ ≤ (fee k δ + k)*(depth n x+extra n k a) := by
  rw [fixed_tariff hk]
  have he := extra_nonneg n k a
  have hf := fee_ge hd hd' k
  have ht := depth_ge hx hxn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [ht,hk',le_mul_of_one_le_right hf ht,mul_nonneg hf he]

theorem balanced_book (hn : 0 < Fintype.card X) (hk : 1 ≤ k)
    (hp : p ≤ Fintype.card X^k) (hx : 1 ≤ x) (hxn : x ≤ Fintype.card X)
    (hd : 0 < δ) (hd' : δ ≤ 1) {L : ℝ}
    (hL : (p:ℝ)*(depth (Fintype.card X) x+extra (Fintype.card X) k a) ≤
      L*cost (Fintype.card X) k x*depth (Fintype.card X) x) :
    ((book X a k p).card:ℝ) ≤ Real.exp
      ((δ + L*(fee k δ + k))*cost (Fintype.card X) k x*depth (Fintype.card X) x) := by
  refine (book_bound hn hk le_rfl hp hx hxn hd hd' a).trans ?_
  rw [Real.exp_le_exp]
  have hx' := zero_lt_one.trans_le hx
  have h₁ := mul_le_mul_of_nonneg_left (fixed_upper hk hx hxn hd hd' a)
    (Nat.cast_nonneg (α:=ℝ) p)
  have h₂ := mul_le_mul_of_nonneg_right hL (add_nonneg (fee_ge hd hd' k) (Nat.cast_nonneg k))
  have h₃ := le_mul_of_one_le_right (by unfold cost; positivity :
    0 ≤ δ*cost (Fintype.card X) k x) (depth_ge hx hxn)
  linarith only [h₁,h₂,h₃]

theorem dense_tariff (hn : 0 < n) (k w a : ℕ) (δ : ℝ) :
    tariff n k w a n δ =
      fee w δ + ((w-k:ℕ):ℝ)*Real.log n + w*extra n k a := by
  rw [tariff,ratio,div_self (by positivity),one_pow,Real.log_one,add_zero]

end
end Flagship.Grouping
