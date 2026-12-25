import EdgeCutoff

/-!
# Certified interval and sharpness even on the small-price subproblem
-/
namespace Flagship.Containers.Routing.Window.Binary
open Finset Function Fragments Profile Precision Pivotal Real
open scoped Classical FinsetFamily
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H G : Graph V} {W S : Finset V}
variable {a b c k κ p q t x y δ : ℝ}

theorem enclosure :
    (33105960/10^8 : ℝ) < cutoff ∧ cutoff < (33105961/10^8 : ℝ) := by
  have hl := abs_le.mp (abs_log_sub_add_sum_range_le
    (by norm_num : |-(86286393/10^9 : ℝ)| < 1) 9)
  have hu := abs_le.mp (abs_log_sub_add_sum_range_le
    (by norm_num : |-(86286394/10^9 : ℝ)| < 1) 9)
  have ha := log_le_log (by norm_num : (0:ℝ) < 1 + 86286393/10^9)
    (add_le_add_right enclosed.1 1)
  have hb := log_le_log (by linarith [root_pos] : (0:ℝ) < 1+root)
    (add_le_add_right enclosed.2 1)
  norm_num [sum_range_succ] at hl hu ha hb
  unfold cutoff
  constructor
  · linarith only [hl.1,ha]
  linarith only [hu.2,hb]

theorem sharp : Estimate.{u} 2 cutoff := (optimal cutoff_pos).mpr le_rfl

theorem failure (hk : 0 < κ) (hu : κ < cutoff) :
    ¬ Thin.{u} 2 κ := mt (optimal_thin hk).mp hu.not_ge

theorem cells [Fintype V] (hq : 0 < q) (hd : δ < 4)
    (hr : ∀ E ∈ H, E.card ≤ 2) (W : Finset V) :
    Decision.LocalMaps H W q δ (cutoff*q) 4 :=
  hereditary cutoff_pos sharp hq hd hr W

end
end Flagship.Containers.Routing.Window.Binary
