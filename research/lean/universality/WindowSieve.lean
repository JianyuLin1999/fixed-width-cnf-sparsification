import PivotSharp

/-!
# An elementary finite sieve with an explicit next-term error
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem pascal_sum (k m : ℕ) :
    (∑ i ∈ range (m+1), (-1:ℝ)^i*(k+1).choose i) = (-1:ℝ)^m*k.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ k m, Nat.cast_add, pow_succ]
    ring

theorem pascal_tail (k m : ℕ) :
    |(∑ i ∈ range m, (-1:ℝ)^i*k.choose i) - mark (k = 0)| ≤ (k.choose m:ℝ) := by
  cases m with
  | zero =>
    simp only [range_zero,sum_empty,zero_sub,abs_neg,Nat.choose_zero_right,Nat.cast_one,mark]
    split <;> norm_num
  | succ m =>
    cases k with
    | zero =>
      rw [sum_range_succ']
      simp [mark]
    | succ k =>
      rw [pascal_sum,Nat.choose_succ_succ,Nat.cast_add,mark,if_neg (by omega),
        sub_zero,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (by positivity)

def binTerm (z i x : ℕ) : ℝ := ((z+i).choose z:ℝ) * x.choose (z+i)

theorem binTerm_eq (z i x : ℕ) : binTerm z i x = (x.choose z:ℝ)*(x-z).choose i := by
  rw [binTerm,mul_comm,← Nat.cast_mul,Nat.choose_mul (by omega : z ≤ z+i),
    Nat.add_sub_cancel_left,Nat.cast_mul]

theorem pascal_at (z x m : ℕ) :
    |(∑ i ∈ range m, (-1:ℝ)^i * binTerm z i x) - mark (x=z)| ≤ binTerm z m x := by
  have ha : mark (x=z) = x.choose z * mark (x-z=0) := by
    rcases lt_trichotomy x z with h|h|h
    · simp [mark,Nat.choose_eq_zero_of_lt h,h.ne]
    · subst x; simp [mark]
    · simp [mark, h.ne',show x-z ≠ 0 by omega]
  simp only [ha, binTerm_eq, mul_left_comm ((-1:ℝ)^_) (x.choose z:ℝ),
    ← Finset.mul_sum, ← mul_sub, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (pascal_tail _ _) (Nat.cast_nonneg _)


end
end Flagship.Containers.Routing.Universality.Pivot
