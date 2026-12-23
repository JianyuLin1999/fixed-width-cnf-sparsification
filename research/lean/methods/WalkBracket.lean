import WalkDiscount

/-!
# A uniform finite bound in and above the empty-row window
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

theorem global_floor (hm : 0 < m) (hr : 0 < r) :
    survival m r / (2 * intensityCost m r) ≤ threshold m r := by
  have hc := cost_ge hm r
  have ht := live_le hm r
  have hp := survive_pos hm r
  have h₀ : 0 < intensityCost m r := zero_lt_one.trans_le hc
  refine salvage hm hr h₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) ?_
  rw [show intensityCost m r * (survival m r / (2 * intensityCost m r)) =
    survival m r / 2 by field_simp]
  linarith only [all_live_lower hm r,add_one_le_exp (-(survival m r / 2))]

theorem positive (hm : 0 < m) (hr : 0 < r) : 0 < threshold m r :=
  (div_pos (survive_pos hm r) (mul_pos (by norm_num) (zero_lt_one.trans_le (cost_ge hm r)))).trans_le
    (global_floor hm hr)

theorem bracket (hm : 0 < m) (hr : 0 < r) :
    exp (-(vacancy m r / (1-zero m))) / (2 * intensityCost m r) ≤ threshold m r ∧
    threshold m r ≤ capacity m r ∧
    capacity m r ≤ exp (-vacancy m r) * (1 + m * exp (-(m*vacancy m r))) := by
  have hh := cost_ge hm r
  obtain ⟨hl,hu⟩ := live_bounds hm r
  exact ⟨(div_le_div_of_nonneg_right hl (by linarith)).trans (global_floor hm hr),
    below hm hr, (near_single hm hr).2.trans (mul_le_mul_of_nonneg_right hu (by positivity))⟩

end
end Flagship.Containers.Routing.Half.Walk
