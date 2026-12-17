import RecordSize

/-!
# Multiplicative width and witness tradeoff for the record dictionary
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


variable (h : inexpensive n k a p x δ)

theorem basic_split (hk : 2 ≤ k) (n : ℕ) (x : ℝ) :
    basic n k x * x = n * cost n k x := by
  rw [basic,cost,mul_assoc,← pow_succ,show k-2+1 = k-1 by omega]
  ring

include h

theorem inexpensive.size (hn : 0 < n) :
    (p:ℝ) ≤ δ*n*x^(k-2) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
  unfold inexpensive basic at h
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (Nat.cast_nonneg (α:=ℝ) a)]

theorem inexpensive.limit (hn : 0 < n) (hx : 1 ≤ x) (hd : 0 < δ) :
    (p:ℝ) ≤ δ*cost n k x := by
  rw [cost,← mul_assoc]
  exact (h.size hn).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by omega)) (by positivity))

theorem inexpensive.cap (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1) : p ≤ n^k := by
  have hp := zero_lt_one.trans_le hx
  have hh := (h.limit hn hx hd).trans (mul_le_of_le_one_left
    (by unfold cost; positivity) hd')
  have he := (le_mul_of_one_le_right (by unfold cost; positivity : 0 ≤ cost n k x)
    (depth_ge hx hxn)).trans (Budget.dense hk hx hxn)
  exact_mod_cast hh.trans he

theorem inexpensive.cut_cost (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hd : 0 < δ) :
    p*(lengthCut n k a x:ℝ) ≤ (enlargement k+1)*δ*cost n k x := by
  have ht := zero_lt_one.trans_le hx
  have hu : 0 < enlargement k := lt_of_lt_of_le (by norm_num) (enlargement_ge k)
  have hc := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ enlargement k*x*(n+a:ℝ)/n)
  have hh := mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg (α:=ℝ) p)
  have hb : p*(enlargement k*x*(n+a:ℝ)/n) ≤ enlargement k*δ*cost n k x := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<n)]
    unfold inexpensive at h
    have he := mul_le_mul_of_nonneg_left h (mul_pos hu ht).le
    linarith only [he,congrArg (fun v => enlargement k*δ*v) (basic_split hk n x)]
  unfold lengthCut
  linarith only [hh,hb,h.limit hn hx hd]

theorem inexpensive.description (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (ha : a ≤ p) (he : (n:ℝ) ≤ δ*demand n k x) :
    ((shortBook n a (lengthCut n k a x) p).card:ℝ) ≤
      Real.exp ((enlargement k+6)*δ*demand n k x) := by
  refine (books_fit hn k a p hx hxn).trans (Real.exp_le_exp.mpr ?_)
  have hD := depth_ge hx hxn
  have hc := mul_le_mul_of_nonneg_right (h.cut_cost hn hk hx hd) (zero_le_one.trans hD)
  have hp := zero_lt_one.trans_le hx
  have hu : (a:ℝ) ≤ δ*demand n k x := by
    apply ((Nat.cast_le.mpr ha).trans (h.limit hn hx hd)).trans
    rw [demand,← mul_assoc]
    exact le_mul_of_one_le_right (by unfold cost; positivity) hD
  unfold demand at *
  linarith only [hc,he,hu,show (1:ℝ) ≤ n by exact_mod_cast hn]

end
end Robust.Wide
