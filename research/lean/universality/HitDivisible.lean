import HitCovered

/-!
# The exact limiting law on divisible orders
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

theorem divisible_window (hΔ : 2 ≤ Δ) (hi : FactorInput Δ) (x : ℝ) :
    Tendsto (fun m : ℕ => degreeSuccess (m*(Δ+1)) Δ (window (m*(Δ+1)) Δ x))
      atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by
  have hm : Tendsto (fun m : ℕ => m*(Δ+1)) atTop atTop := by
    exact tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m (Nat.succ_pos Δ)) tendsto_id
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ((joint_limit hΔ hi x).comp hm)
  rw [missingLaw,sub_sub_cancel] at hl
  have hu := ((window_ceiling hΔ x 0).comp hm).add_const (coveredLaw x)
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hm.eventually (window_bounds hΔ x)] with m h
    rw [Function.comp_apply,degree_bad]
    exact sub_le_sub_left (coin_mono h.1 h.2.2.1 (fun G _ => mark_order Or.inl)) 1
  filter_upwards [hm.eventually (window_bounds hΔ x)] with m h
  rw [Function.comp_apply]
  have he : windowLaw (m*(Δ+1)) 0 Δ x = coveredLaw x := by
    simp [windowLaw,cutoff,extra,none_law]
  rw [he]
  refine le_trans (b:=universalChance (m*(Δ+1)) 0 Δ x) ?_
    (sub_le_iff_le_add.mp (le_max_left _ _))
  unfold universalChance
  simp only [Nat.sub_zero]
  exact coin_mono h.1 h.2.2.1 fun G _ => mark_order on_self

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
