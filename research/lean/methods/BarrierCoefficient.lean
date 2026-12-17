import BarrierLarge

/-!
# The full level has large indivisible weight
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem choose_lb (hk : 0 < k) (hn : 2*k ≤ n) :
    ((n:ℝ)/2/k)^k ≤ n.choose k := by
  apply le_trans _ (Nat.pow_le_choose (α:=ℝ) k n)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h : (n:ℝ)/2 ≤ (↑(n+1-k):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h' : 2*(k:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_pow _ (k:ℝ)]
  have hf : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) h _)
    (by exact_mod_cast Nat.factorial_pos k) hf

omit [DecidableEq V] in
theorem Scale.wide (g : Scale W D k s p t a z) : 2*k ≤ W.card := by
  have h₁ : (k:ℝ) ≤ a*W.card := by
    rw [g.size];exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ g.hz)
  have h₂ : a ≤ 1/4 := by linarith [g.slack,g.unit]
  have hh : 2*(k:ℝ) ≤ W.card := by
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) W.card),
      Nat.cast_nonneg (α:=ℝ) W.card]
  exact_mod_cast hh

omit [DecidableEq V] in
theorem Scale.price_level (g : Scale W D k s p t a z) (hb : 0 < b)
    (hq : 0 < q) (hc : a ≤ b*q) :
    (z^2/(2*b))^k ≤ W.card.choose k * q^k := by
  have hk : 0 < k := by have := g.step;omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  apply le_trans _ (mul_le_mul_of_nonneg_right (choose_lb hk g.wide) (pow_nonneg hq.le k))
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) W.card),g.size]

end
end Flagship.Containers.Routing.RatioBound.Barrier
