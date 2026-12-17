import TunedFamily

/-!
# The normalized obstruction absorbs a full bit per surplus coordinate
-/
namespace Robust.Scale
open Finset Filter Design Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {k n t w W : ℕ} {s x c C T α : ℝ}

open Typical
variable {ρ : ℝ}

theorem bill_le (hk : 2 ≤ k) (hc : 1 ≤ C) (hx : 1 ≤ level n s) (h₀ : Placement k n t w s α C)
    (ht : 1 ≤ Real.log t) :
    factor C k*demand n k (level n s) ≤ (incidenceCount k t w:ℝ)*Real.log t/4 := by
  have h₁ := h₀.cost_le (by omega) hc hx
  have h₂ := h₀.depth_le hx ht
  have hp := positive k w
  have hc' := zero_lt_one.trans_le hc
  have h₃ : (t:ℝ)*h k w^k ≤ 4^k*(incidenceCount k t w:ℝ) := by
    rw [h]; exact_mod_cast large_counts hk t w
  have hd := zero_le_one.trans (depth_ge hx (level_le n s))
  have ht' := zero_le_one.trans ht
  unfold demand
  generalize incidenceCount k t w = J at *
  generalize h k w = b at *
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) h₂ hd (by positivity))
    (factor_pos k hc).le).trans ?_
  apply le_of_eq
  rw [factor]
  field_simp
  ring

theorem padding {a b : ℝ} (h₁ : (n:ℝ) ≤ a) (h₂ : a ≤ b/4) (hρ : ρ ≤ 1/100)
    (D : Dictionary n) (hd : (D.card:ℝ) ≤ Real.exp a) :
    (2:ℝ)^n*D.card ≤ Real.exp ((1-20*ρ)*b) := by
  have he : (2:ℝ)^n ≤ Real.exp n := by
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀
      (by norm_num) Real.exp_one_gt_two.le n
  refine le_trans (mul_le_mul he hd (by positivity) (by positivity)) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hb : 0 ≤ b := by linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) n]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hρ hb,hb]

theorem paid_union (hn : 0 < n) (hp : 0 < ρ) (h₀ : s+1+Real.log n ≤ ρ/64*((t:ℝ)*w)) :
    2*Real.exp s*cut ρ t w ≤ (n:ℝ)⁻¹ := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,show (n:ℝ)⁻¹ = Real.exp (-Real.log n) by
    rw [Real.exp_neg,Real.exp_log (by positivity)],Real.exp_le_exp]
  linarith only [h₀,show 0 ≤ ρ*((t:ℝ)*w) by positivity]

end
end Robust.Scale
