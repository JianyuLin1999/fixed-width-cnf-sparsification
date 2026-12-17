import BarrierScale

/-!
# The empty-prefix contribution relative to the total mass
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem Scale.total_top (g : Scale W D k s p t a z) :
    total (family W D k s) (W ∪ D) a t p ≤
      base W p t * (2048:ℝ)^k * z^(2*s+(k-1-s)) := by
  have h₁ := g.hz
  have h₂ := base_pos W p t
  have h₃ := base_pos D p t
  have hh : trunc W s (odds a) + base D p t * trunc W (k-1) (odds a) ≤
      2 * (z^(2*s)*9^k) := by
    apply le_trans (add_le_add (g.polynomial s)
      (mul_le_mul_of_nonneg_left (g.polynomial (k-1)) h₃.le))
    rw [←mul_assoc,two_mul (z^(2*s)*9^k)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right g.reduce (by positivity))
  apply (mass_top g.toParams g.ha.le).trans
  have hp := g.ha
  have hm := odds_nonneg hp.le
  have h₄ : (2:ℝ) ≤ 2^k := by
    exact le_self_pow₀ (by norm_num) (by have := g.step;omega)
  calc
    _ ≤ (8^k * z^(k-1-s)) * (base W p t * 12^k * (2 * (z^(2*s)*9^k))) := by
      have := trunc_pos hm W s
      have := trunc_pos hm W (k-1)
      exact mul_le_mul g.overhead (mul_le_mul_of_nonneg_left hh (by positivity))
        (by positivity) (by positivity)
    _ = base W p t * (2 * ((8*12*9:ℝ)^k)) * z^(2*s+(k-1-s)) := by
      rw [mul_pow,mul_pow,pow_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ h₂.le
      apply (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (8*12*9:ℝ)^k)).trans
      rw [←mul_pow];exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem total_pos (g : Params W D k s p t) (ha : 0 ≤ a) :
    0 < total (family W D k s) (W ∪ D) a t p := by
  have hs := g.step
  have hl : Legal (family W D k s) ∅ := clear.mpr (by simp;omega)
  apply sum_pos' (fun X _ => weight_nn ha g.positive.le g.hp _ _ _)
  exact ⟨∅,mem_powerset.mpr (empty_subset _),by
    rw [weight,card_empty,pow_zero,one_mul]
    exact val_pos g.positive.le (by linarith [g.hp]) hl _⟩

end
end Flagship.Containers.Routing.RatioBound.Barrier
