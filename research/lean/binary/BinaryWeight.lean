import DegreeChoice

/-!
# A multiplicative bound for both types of binary split
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def envelope (n : ℕ) (D x : ℝ) (m t : ℕ) :=
  Real.exp ((2/x)*m + Real.log x * (n/(8*D) + 1 - t))

theorem follows (hn : (t:ℝ) ≤ n/(8*D) + 1) (hx : 2 ≤ x) :
    1 ≤ envelope n D x m t := by
  have hx' : 0 < x := by linarith
  apply Real.one_le_exp
  exact add_nonneg (by positivity)
    (mul_nonneg (Real.log_nonneg (by linarith)) (sub_nonneg.mpr hn))

theorem two_sided (hx : 2 ≤ x) (ha : (a:ℝ)+x ≤ m) (hb : (b:ℝ)+x ≤ m) :
    envelope n D x a t + envelope n D x b t ≤ envelope n D x m t := by
  have hp : 0 < x := by linarith
  have step : ∀ {l : ℕ}, (l:ℝ)+x ≤ m → envelope n D x l t * 2 ≤ envelope n D x m t := by
    intro l h
    have h₀ : 2 ≤ Real.exp (2:ℝ) := by linarith [Real.add_one_le_exp 2]
    unfold envelope
    refine le_trans (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le) ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2/x by positivity)
    rw [mul_add,div_mul_cancel₀ _ hp.ne'] at hh
    linarith
  linarith only [step ha,step hb]

theorem pair_price (hx : 2 ≤ x) : Real.exp (-(2/x)) + Real.exp (-Real.log x) ≤ 1 := by
  have hp : 0 < x := by linarith
  have he : 0 < 2/x+1 := by positivity
  rw [Real.exp_neg,Real.exp_neg,Real.exp_log hp]
  refine le_trans (add_le_add_left ((inv_le_inv₀ (Real.exp_pos _) he).mpr
    (Real.add_one_le_exp (2/x))) _) ?_
  field_simp
  linarith

theorem one_sided (hx : 2 ≤ x) (ha : a < m) (hb : b ≤ m) :
    envelope n D x a t + envelope n D x b (t+1) ≤ envelope n D x m t := by
  have hp : 0 < x := by linarith
  have hh : (a:ℝ) + 1 ≤ m := by exact_mod_cast ha
  have hu : (b:ℝ) ≤ m := by exact_mod_cast hb
  have hq : 0 ≤ 2/x := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_price hx)
    (show 0 ≤ envelope n D x m t from (Real.exp_pos _).le) |>.trans_eq (mul_one _))
  unfold envelope
  rw [mul_add,← Real.exp_add,← Real.exp_add,Nat.cast_add,Nat.cast_one]
  apply add_le_add
  · rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hh hq]
  · rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu hq]

end
end Flagship.Binary
