import HeadTransfer
import RootLoss

/-!
# The price of one more coordinate in a weighted count
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {a u b : ℝ}

theorem pay (ha : 0 < a) (hu : u*a ≤ jointLoss a a)
    (hb : 0 ≤ b) (hb' : b ≤ a) :
    u*b ≤ jointLoss a b := by
  have he : a * (b/a) ≤ b := by rw [mul_div_cancel₀ _ ha.ne']
  have hs := joint_scaled ha.le (div_nonneg hb ha.le) ((div_le_one ha).mpr hb') he
  exact le_trans (by field_simp; linarith only [mul_le_mul_of_nonneg_right hu hb] :
    u*b ≤ jointLoss a a * (b/a)) hs

theorem quarter (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a/4*a ≤ jointLoss a a := by
  have h₁ := chance_half ha ha'
  have h₂ : chance (jointLoss a a) ≤ jointLoss a a := by
    rw [chance]
    linarith [Real.add_one_le_exp (-jointLoss a a)]
  rw [joint_exact ha] at h₂
  nlinarith [mul_self_le_mul_self ha h₁]

theorem mix (ha : 0 < a) (hu : u*a ≤ jointLoss a a)
    (hb : 0 ≤ b) (hb' : b ≤ a) (x : ℝ) :
    (1-chance a) * Real.exp (-x) + chance a * Real.exp (-(x+b)) ≤
      Real.exp (-(x + u*b)) := by
  rw [neg_add,neg_add,Real.exp_add,Real.exp_add]
  have h := Real.exp_le_exp.mpr (neg_le_neg (pay ha hu hb hb'))
  rw [jointLoss,neg_neg,Real.exp_log (joint_ok ha.le _)] at h
  unfold chance at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le]

end
end Flagship.Containers.Routing.Degree
