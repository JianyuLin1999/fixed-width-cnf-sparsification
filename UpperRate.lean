import SparsificationLemma.Cal.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A real choice of Calabro's branching parameter. The parameter is
allowed to depend on the width. The logarithm in its upper bound is
retained, and the bound on the number of leaves uses precisely the same
parameter. No dyadic rounding of the output exponent is needed. -/

namespace ExactWidth.Upper
open SparsificationLemma

/-- At each sufficiently small real rate we can choose one integer
parameter for both the sharp terminal degree estimate and Calabro's
tree bound. This includes width two without increasing the width. -/
theorem choose_alpha (k : ℕ) (hk : 2 ≤ k) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ α : ℕ, 1 ≤ α ∧ k^2 ≤ α ∧ Cal.yC k α ≤ ε ∧
        32 * (α : ℝ) ≤ B * (Real.log (1/ε)/ε) := by
  let A : ℝ := 32 * ((k : ℝ) - 1)^2
  let T : ℝ := 128 + (k : ℝ)^2 + A
  have kr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have a1 : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg ((k:ℝ)-2)]
  have ap : 0 < A := by linarith
  have t128 : 128 ≤ T := by dsimp [T]; nlinarith [sq_nonneg (k:ℝ)]
  have tp : 0 < T := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨32*((4*A+1)/Real.log 2),1/T,by positivity,by positivity,?_⟩
  intro ε ep small
  let z : ℝ := 1/ε
  have zpos : 0 < z := by dsimp [z]; positivity
  have tz : T ≤ z := by
    apply (le_div_iff₀ ep).2
    simpa [mul_comm] using (le_div_iff₀ tp).1 small
  have az : A ≤ z := by dsimp [T] at tz; nlinarith [sq_nonneg (k:ℝ)]
  have kz : (k:ℝ)^2 + 2 ≤ z := by dsimp [T] at tz; linarith
  have z128 : 128 ≤ z := t128.trans tz
  have smallLog : Real.log 2 ≤ Real.log z :=
    Real.log_le_log (by norm_num) (by linarith)
  have logpos : 0 < Real.log z := l2.trans_le smallLog
  have xlarge : 128 ≤ A * z := by nlinarith [mul_le_mul_of_nonneg_right a1 zpos.le]
  have logx : Real.logb 2 (A*z) ≤ (2*Real.log z)/Real.log 2 := by
    rw [Real.logb]
    apply div_le_div_of_nonneg_right _ l2.le
    have hx : A*z ≤ z^2 := by nlinarith [mul_le_mul_of_nonneg_right az zpos.le]
    simpa using (Real.log_le_log (mul_pos ap zpos) hx).trans_eq (Real.log_pow z 2)
  let U : ℝ := (4*A/Real.log 2)*(Real.log z*z)
  have big : 2*(A*z)*Real.logb 2 (A*z) ≤ U := by
    calc
      _ ≤ 2*(A*z)*((2*Real.log z)/Real.log 2) :=
        mul_le_mul_of_nonneg_left logx (by positivity)
      _ = U := by dsimp [U]; ring
  have u0 : 0 ≤ U := by dsimp [U]; positivity
  let α := ⌈U⌉₊ + k^2 + 1
  have hα : (⌈U⌉₊ : ℝ) ≤ α := by dsimp [α]; push_cast; nlinarith [sq_nonneg (k:ℝ)]
  have ub : U ≤ (α:ℝ) := (Nat.le_ceil _).trans hα
  have ceil' : (⌈U⌉₊ : ℝ) ≤ U+1 := (Nat.ceil_lt_add_one u0).le
  refine ⟨α, by dsimp [α]; omega, by dsimp [α]; omega,?_,?_⟩
  · apply Cal.stYLe k α ε hk ep
    · simpa [A,z,div_eq_mul_inv] using xlarge
    · have : 2*(A*z)*Real.logb 2 (A*z) ≤ 32*(α:ℝ) := by
        have : 0 ≤ (α:ℝ) := Nat.cast_nonneg α
        linarith only [this, big, ub]
      simpa [A,z,div_eq_mul_inv] using this
  · have price : (k:ℝ)^2 + 2 ≤ (Real.log z*z)/Real.log 2 := by
      apply kz.trans
      apply (le_div_iff₀ l2).2
      simpa [mul_comm] using (mul_le_mul_of_nonneg_right smallLog zpos.le)
    have cα : (α:ℝ) ≤ U + (k:ℝ)^2 + 2 := by
      dsimp only [α]; push_cast; linarith
    calc
      32*(α:ℝ) ≤ 32*(U+(Real.log z*z)/Real.log 2) := by linarith only [price, cα]
      _ = 32*((4*A+1)/Real.log 2)*(Real.log (1/ε)/ε) := by dsimp [U,z]; ring
end ExactWidth.Upper
