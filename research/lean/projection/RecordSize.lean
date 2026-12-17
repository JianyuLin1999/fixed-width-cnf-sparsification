import RecordCover

/-!
# The information price of each short record
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


def enlargement (k : ℕ) := 8*((k:ℝ)+1)
def lengthCut (n k a : ℕ) (x : ℝ) := ⌈enlargement k*x*(n+a:ℝ)/n⌉₊
def basic (n k : ℕ) (x : ℝ) := (n:ℝ)^2 * x^(k-2)
def inexpensive (n k a p : ℕ) (x δ : ℝ) :=
  (p:ℝ)*(n+a:ℝ) ≤ δ * basic n k x

theorem enlargement_ge (k : ℕ) : 2 ≤ enlargement k := by
  unfold enlargement
  linarith only [Nat.cast_nonneg (α:=ℝ) k]

theorem length_lower (hn : 0 < n) (k a : ℕ) (hx : 1 ≤ x) :
    2*x*(n+a:ℝ) ≤ lengthCut n k a x * (n:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp
    (Nat.le_ceil (enlargement k*x*(n+a:ℝ)/n))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (enlargement_ge k) hp.le) (by positivity)).trans he

theorem length_pos (hn : 0 < n) (k a : ℕ) (hx : 1 ≤ x) :
    0 < lengthCut n k a x := by
  have hh := length_lower hn k a hx
  have hp := zero_lt_one.trans_le hx
  exact Nat.cast_pos.mp (pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hh) (Nat.cast_nonneg _))

theorem letters_fit (hn : 0 < n) (k a : ℕ) (hx : 1 ≤ x) (hxn : x ≤ n) :
    (B ((n+a)*2) (lengthCut n k a x):ℝ) ≤ Real.exp (lengthCut n k a x * depth n x) := by
  have hp := zero_lt_one.trans_le hx
  have hT := (one_le_div hp).mpr hxn
  have he : (((n+a)*2:ℕ):ℝ) ≤ lengthCut n k a x * ((n:ℝ)/x) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    push_cast
    linarith only [length_lower hn k a hx]
  simpa only [depth,mul_add,mul_one] using tilted hT he (lengthCut n k a x)

theorem books_fit (hn : 0 < n) (k a p : ℕ) (hx : 1 ≤ x) (hxn : x ≤ n) :
    ((shortBook n a (lengthCut n k a x) p).card:ℝ) ≤
      Real.exp (1+p*lengthCut n k a x*depth n x+2*(n+a:ℝ)) := by
  let w := lengthCut n k a x
  let T := Real.exp (w*depth n x)
  have hT : 1 ≤ T := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
    (zero_le_one.trans (depth_ge hx hxn)))
  have h₁ := tilted hT (show (B ((n+a)*2) w:ℝ) ≤ 1*T by
    rw [one_mul];exact letters_fit hn k a hx hxn) p
  unfold T at h₁
  rw [Real.log_exp] at h₁
  have h₂ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le ((n+a)*2)
  rw [← Real.exp_nat_mul] at h₂
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (record_card n a w p)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  refine hh.trans ((mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  unfold w
  exact le_of_eq (by ring)

end
end Robust.Wide
