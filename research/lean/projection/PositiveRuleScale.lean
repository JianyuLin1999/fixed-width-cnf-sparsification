import ErrorRates
import GlobalDictionary

/-!
# Cost and total witness budget after scaling
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube

open Robust.Scale Filter
variable {β δ s C α : ℝ} {t n M : ℕ}


theorem direct_cost (hk : 2 ≤ k) (hc : 1 ≤ C) (hx : 1 ≤ level n s)
    (h₀ : Placement k n t w s α C) :
    factor C k * Flagship.Grouping.cost n k (level n s) ≤
      (1-1/2:ℝ)*t*Fintype.card (labels k k w) := by
  have h₁ := h₀.cost_le (by omega) hc hx
  have h₂ : (h k w)^k ≤ 4^k * (Fintype.card (labels k k w):ℝ) := by
    rw [h,widthUnit]
    exact_mod_cast cores_ge k k (Mixing.dim_pos (q:=w) (r:=k) le_rfl)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) t)
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₃ (pow_nonneg (zero_le_one.trans hc) _))
  have hp := zero_lt_one.trans_le hc
  refine (mul_le_mul_of_nonneg_left h₄ (factor_pos k hc).le).trans ?_
  rw [factor]
  field_simp
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (labels k k w)))]

theorem enough_budget (k : ℕ) (hn : 0 < n) (hs : 0 ≤ s)
    (h₀ : Placement k n t w s (constant k/4) C) :
    2*Real.exp s * recallFee k t w (1/2) ≤ (n:ℝ)⁻¹ := by
  have he : (2:ℝ)*2 ≤ Real.exp 2 := by
    conv => rhs; rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    exact mul_le_mul Real.exp_one_gt_two.le Real.exp_one_gt_two.le
      (by norm_num) (Real.exp_pos _).le
  rw [recallFee,show (n:ℝ)⁻¹ = Real.exp (-Real.log n) by
    rw [Real.exp_neg,Real.exp_log (by positivity)]]
  refine le_trans (le_of_eq (by ring : _ = 2*2*Real.exp s*Real.exp (-(constant k*(1/2)*t*w)))) ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h₀.budget,hs,Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)]

end
end Robust.Explicit
