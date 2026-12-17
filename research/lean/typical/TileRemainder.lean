import TileTail

/-!
# Boundary tiles and comparison with the full binomial volume
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable (f : (Fin d × U) ↪ Fin n)


theorem volume_price (hk : 2*k ≤ n) :
    (n:ℝ)^k ≤ (2:ℝ)^k * (k.factorial:ℝ) * n.choose k := by
  have he := Nat.pow_sub_le_descFactorial n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  have hu : n^k ≤ 2^k*(k.factorial * n.choose k) := by
    apply le_trans _ (Nat.mul_le_mul_left _ he)
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  rw [mul_assoc]
  exact_mod_cast hu

theorem floor_volume (hn : n < d*u+u) (ha' : a ≤ 1)
    (he : (k:ℝ)*u ≤ a*n) :
    (1-(k:ℝ)*a)*n.choose k ≤ (d.choose k:ℝ)*((u:ℝ)^k) := by
  have hl : (1-a)*n ≤ (↑(d+1-k:ℕ):ℝ)*u := by
    have hh : (d:ℝ)+1-k ≤ ↑(d+1-k:ℕ) := by
      by_cases h : k ≤ d+1
      · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
      rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
      have hx : (d:ℝ)+1 ≤ k := by exact_mod_cast le_of_not_ge h
      linarith
    have hv : (n:ℝ) < d*u+u := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) u)]
  have hb : 1-(k:ℝ)*a ≤ (1-a)^k := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -a by linarith) k
  have hv : (k.factorial:ℝ)*n.choose k ≤ (n:ℝ)^k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm.le.trans
      (Nat.descFactorial_le_pow _ _)
  have hd : (↑(d+1-k:ℕ):ℝ)^k ≤ (k.factorial:ℝ)*d.choose k := by
    exact_mod_cast (Nat.pow_sub_le_descFactorial d k).trans
      (Nat.descFactorial_eq_factorial_mul_choose d k).le
  have hq := sub_nonneg.mpr ha'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k.factorial by exact_mod_cast Nat.factorial_pos k)
  calc
    _ = (1-(k:ℝ)*a)*((k.factorial:ℝ)*n.choose k) := by ring
    _ ≤ (1-a)^k*(n:ℝ)^k := mul_le_mul hb hv (by positivity) (by positivity)
    _ ≤ (↑(d+1-k:ℕ):ℝ)^k*(u:ℝ)^k := by
      rw [←mul_pow,←mul_pow]
      exact pow_le_pow_left₀ (by positivity) hl _
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hd (by positivity)

omit [DecidableEq U] in
theorem remainder (hn : n < d*Fintype.card U + Fintype.card U)
    (ha' : a ≤ 1) (he : (k:ℝ)*Fintype.card U ≤ a*n) :
    ((spareEdges f k).card:ℝ) ≤ k*a*n.choose k := by
  have h := total_volume f k
  rw [slice,Fintype.card_fin] at h
  linarith [floor_volume hn ha' he]

theorem exp_floor (hk : 1 ≤ k) (hn : 1 ≤ n) (h : exp L ≤ (n:ℝ)^(k-1)) :
    exp ((1/(k:ℝ))*L) ≤ n := by
  apply le_of_pow_le_pow_left₀ (n:=k) (by omega) (by positivity)
  rw [←exp_nat_mul,←mul_assoc,mul_one_div_cancel (by positivity : (k:ℝ) ≠ 0),one_mul]
  exact h.trans (pow_le_pow_right₀ (by exact_mod_cast hn) (by omega))

end
end Typical.Boxes
