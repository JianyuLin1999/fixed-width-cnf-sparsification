import BarrierEnvelope

/-!
# A finite scale with a tunable number of points in the second block
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

structure Scale (W D : Finset V) (k s : ℕ) (p t a z : ℝ) : Prop extends
    Params W D k s p t where
  ha : 0 < a
  slack : 4*a ≤ p
  hz : 1 ≤ z
  size : a * W.card = z^2*k
  aux : D.card ≤ W.card
  shield : (12:ℝ)^k * z^(2*(k-1-s)) ≤ Real.exp (D.card*(p/2))
  overhead : Real.exp (D.card*a) ≤ 8^k * z^(k-1-s)

omit [DecidableEq V]
theorem Scale.product (g : Scale W D k s p t a z) :
    base D p t * ((12:ℝ)^k * z^(2*(k-1-s))) ≤ 1 := by
  have h₁ : D.card * (p/4-t) ≤ -(D.card*(p/2)) := by
    linarith [mul_le_mul_of_nonneg_left g.ht (Nat.cast_nonneg (α:=ℝ) D.card)]
  apply (mul_le_mul (Real.exp_le_exp.mpr h₁) g.shield
    (by have := g.hz;positivity) (by positivity)).trans
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem Scale.block (g : Scale W D k s p t a z) : base D p t * (12:ℝ)^k ≤ 1 := by
  have h := g.product
  rw [←mul_assoc] at h
  exact (le_mul_of_one_le_right (mul_nonneg (base_pos _ _ _).le (by positivity))
    (one_le_pow₀ g.hz)).trans h

theorem Scale.reduce (g : Scale W D k s p t a z) :
    base D p t * z^(2*(k-1)) ≤ z^(2*s) := by
  have hh := g.step
  have hz := g.hz
  have hb := base_pos D p t
  have h : base D p t * z^(2*(k-1-s)) ≤ 1 := by
    apply le_trans _ g.product
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) hb.le
  rw [show 2*(k-1)=2*(k-1-s)+2*s by omega,pow_add,←mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h

theorem Scale.polynomial (g : Scale W D k s p t a z) (i : ℕ) :
    trunc W i (odds a) ≤ z^(2*i)*9^k := by
  have h₁ := g.ha
  have h₂ := g.hz
  have h₃ : W.card*(odds a/z^2) ≤ (k:ℝ)*2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [g.size,mul_le_mul_of_nonneg_left
      (short_odds h₁.le (by linarith [g.slack,g.unit])) (Nat.cast_nonneg (α:=ℝ) W.card)]
  apply (trunc_bound (odds_nonneg h₁.le) (one_le_pow₀ h₂ (n:=2)) W i).trans
  rw [pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.exp_le_exp.mpr h₃).trans
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show (2:ℝ)=(2:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 3 by
    linarith [Real.exp_one_lt_d9]) 2).trans (by norm_num)

end
end Flagship.Containers.Routing.RatioBound.Barrier
