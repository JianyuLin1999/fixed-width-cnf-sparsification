import SpectrumTune

/-!
# A uniform finite-dimensional formula across every moving threshold
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Filter Topology

theorem all_prices (hr : 1 ≤ r) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ T, 0 ≤ T → T ≤ M → ∀ strict : Bool,
      |exp (t*T) * worst r T t strict - envelope r (index r M) T t| ≤ C*(log t)^2/t := by
  let h := max 12 r
  have hr' : r ≤ 2^h := (le_max_right _ _).trans Nat.lt_two_pow_self.le
  obtain ⟨x,hx,hx',hn⟩ := cap hr hM
  obtain ⟨L,a,_,ha,hC⟩ := controlled hr (show 0 ≤ 2*(M+1) by positivity)
  have hk := index_pos hr hM
  refine ⟨factor h (index r M) a,?_,?_⟩
  · have : 0 < index r M := hk
    unfold factor prefactor
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*L),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tune_limit.eventually (gt_mem_nhds hx),
    tune_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    tune_bill (index r M)] with t ht hl ht' hd hd' hb
  intro T hT hu strict
  have hp : 0 < tune t := by
    have : 0 < log t := lt_of_lt_of_le one_pos ht'
    unfold tune
    positivity
  exact (panel_bound hr hT (le_max_left _ _) hr' hk hp hd'.le hb hd.le
    (by linarith) (hn T hT hu) (by linarith) hC ha ht hl strict).trans
    (tune_price _ _ _ ht ht' hd'.le)

theorem moving_prices {f : ℝ → ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M) (strict : Bool)
    (hf : ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ M) :
    Tendsto (fun t => exp (t*f t) * worst r (f t) t strict -
      envelope r (index r M) (f t) t) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := all_prices hr hM
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (precision_limit C) (.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [hf,hc] with t ht hu
  simpa only [sub_zero,Real.norm_eq_abs] using hu _ ht.1 ht.2 strict

end
end Flagship.Containers.Routing.Precision.Spectrum
