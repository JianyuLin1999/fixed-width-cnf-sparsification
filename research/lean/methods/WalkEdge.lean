import WalkPhase

/-!
# Collapse of the normalized price at and beyond the endpoint
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

theorem vanishing : Tendsto fraction atTop (𝓝 0) := by
  have h₁ := tendsto_exp_neg_atTop_nhds_zero.div_atTop tendsto_exp_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x:=(0:ℝ))) h₁ (fun t => (fraction_pos t).le) ?_
  intro t
  change fraction t ≤ exp (-t) / exp t
  unfold fraction
  rw [tanh_eq,show (1 - (exp t-exp (-t))/(exp t+exp (-t))) / 2 =
    exp (-t) / (exp t + exp (-t)) by field_simp;ring]
  exact div_le_div_of_nonneg_left (exp_pos _).le (exp_pos t) (le_add_of_nonneg_right (exp_pos _).le)

theorem high (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hc : log 2 ≤ c) (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 c)) :
    Tendsto (fun n => threshold (M n) (R n) / M n) atTop (𝓝 0) ∧
    Tendsto (fun n => capacity (M n) (R n) / M n) atTop (𝓝 0) := by
  have h₀ : ∀ᶠ n in atTop, 0 ≤ threshold (M n) (R n) / M n := by
    filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0] with n hn hk
    exact div_nonneg (nonnegative hn hk) (Nat.cast_nonneg _)
  have hl : ∀ᶠ n in atTop, threshold (M n) (R n) / M n ≤ capacity (M n) (R n) / M n := by
    filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0] with n hn hk
    exact div_le_div_of_nonneg_right (below hn hk) (Nat.cast_nonneg _)
  have hu : Tendsto (fun n => capacity (M n) (R n) / M n) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro d hd
      filter_upwards [h₀,hl] with n h₁ h₂
      exact hd.trans_le (h₁.trans h₂)
    intro d hd
    obtain ⟨t,ht,hs⟩ := ((vanishing.eventually_lt_const hd).and (eventually_gt_atTop 0)).exists
    exact upper_eventually hm hr h hs ((under hs).trans_le hc) ht
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu h₀ hl,hu⟩

end
end Flagship.Containers.Routing.Half.Walk
