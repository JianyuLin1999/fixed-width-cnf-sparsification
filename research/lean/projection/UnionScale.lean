import FamilyScale
import BudgetScale

/-!
# The common scale for the number of pieces, width and description length
-/
namespace Robust.Scale
open Finset Filter Design Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {k n t w W : ℕ} {s x c C T α : ℝ}

def ratio (n : ℕ) (s : ℝ) := (n:ℝ)/max 1 s
def level (n : ℕ) (s : ℝ) := min (n:ℝ) (ratio n s*(1+Real.log (ratio n s)))

theorem level_le (n : ℕ) (s : ℝ) : level n s ≤ n := min_le_left _ _

theorem ratio_large (hn : T ≤ n) (hT : 1 ≤ T) (hs : s ≤ T⁻¹*n) :
    T ≤ ratio n s := by
  have ht := zero_lt_one.trans_le hT
  rw [ratio,le_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  rcases le_total s 1 with h|h
  · rwa [max_eq_left h,mul_one]
  rw [max_eq_right h]
  rwa [inv_mul_eq_div,le_div_iff₀ ht,mul_comm] at hs

theorem level_ge (h : 1 ≤ ratio n s) : ratio n s ≤ level n s := by
  refine le_min ?_ (le_mul_of_one_le_right (zero_le_one.trans h)
    (le_add_of_nonneg_right (Real.log_nonneg h)))
  exact div_le_self (by positivity) (le_max_left _ _)

theorem large (hT : 1 ≤ T) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℝ, s ≤ c*n → 1 ≤ ratio n s ∧ T ≤ level n s := by
  refine ⟨T⁻¹,inv_pos.mpr (zero_lt_one.trans_le hT),inv_le_one_of_one_le₀ hT,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n hn
  intro s hs
  have h := ratio_large hn hT hs
  exact ⟨hT.trans h,h.trans (level_ge (hT.trans h))⟩

theorem throughput (h : 1 ≤ ratio n s) :
    s*level n s ≤ n*(1+Real.log (level n s)) := by
  have h₀ := zero_lt_one.trans_le h
  have hx := h₀.trans_le (level_ge h)
  have hm : 0 < max 1 s := zero_lt_one.trans_le (le_max_left _ _)
  have hr : max 1 s*ratio n s = n := by rw [ratio,mul_div_cancel₀ _ hm.ne']
  calc
    _ ≤ max 1 s*level n s := by gcongr; exact le_max_right _ _
    _ ≤ max 1 s*(ratio n s*(1+Real.log (ratio n s))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
    _ ≤ _ := by
      rw [← mul_assoc,hr]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (Real.log_le_log h₀ (level_ge h)) _) (by positivity)

theorem logarithm (hx : 1 ≤ x) (hn : x ≤ n) :
    (1+Real.log n)*x ≤ n*(1+Real.log x) := by
  have hp := zero_lt_one.trans_le hx
  have h₁ := hp.trans_le hn
  have h := Real.log_le_sub_one_of_pos (div_pos h₁ hp)
  rw [Real.log_div h₁.ne' hp.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hn (Real.log_nonneg hx)]

theorem both (h : 1 ≤ ratio n s) :
    (s+1+Real.log n)*level n s ≤ 2*n*(1+Real.log (level n s)) := by
  linarith only [throughput h,logarithm (h.trans (level_ge h)) (level_le n s)]

end
end Robust.Scale
