import HitOmissions

/-!
# The Poisson law with any fixed slack when the target order is divisible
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

open OrderLaw
variable {R Q : Finset (Host n)}

open Twins

theorem window_floor (hp : 0 ≤ p) (hu : p ≤ 1) (Δ k : ℕ) :
    (coin (pairs n) p fun G => mark (isolatedCount Δ G ≤ k)) - unpaidRate n Δ k ≤
      coin (pairs n) p fun G => mark (UniversalOn G (n-k) Δ) := by
  rw [sub_le_iff_le_add,unpaidRate,←trial_base,←trial_base,←trial_ordering p,←trial_add]
  apply trial_order hp hu
  intro B _ R _ hb
  exact split_le fun hc => or_iff_not_imp_right.mpr fun hf => after_delete hf hb hc le_rfl

theorem window_half (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (k : ℕ) (x : ℝ) :
    Tendsto (fun n => max (poissonLE (Real.exp (-x)) k - universalChance n k Δ x) 0)
      atTop (𝓝 0) := by
  have h := ((window_poisson hΔ x k).sub (unpaid_limit hΔ hi k))
  rw [sub_zero] at h
  have hh := (h.const_sub (poissonLE (Real.exp (-x)) k)).max (tendsto_const_nhds (x:=0))
  rw [sub_self,max_self] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => le_max_right ..) ?_
  filter_upwards [window_bounds hΔ x] with n hp
  exact max_le_max (sub_le_sub_left (window_floor hp.1 hp.2.2.1 Δ k) _) le_rfl

theorem omit_law (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (k : ℕ) (x : ℝ) :
    Tendsto (fun m => universalChance (m*(Δ+1)+k) k Δ x) atTop
      (𝓝 (poissonLE (Real.exp (-x)) k)) := by
  have hl := ((window_poisson hΔ x k).sub (unpaid_limit hΔ hi k)).comp (progression k Δ)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
    ((window_poisson hΔ x k).comp (progression k Δ)) ?_ ?_
  · filter_upwards [(progression k Δ).eventually (window_bounds hΔ x)] with m hp
    exact window_floor hp.1 hp.2.2.1 Δ k
  filter_upwards [(progression k Δ).eventually (window_bounds hΔ x)] with m hp
  refine coin_mono hp.1 hp.2.2.1 fun G _ => ?_
  have hd : Δ+1 ∣ (m*(Δ+1)+k)-k := by rw [Nat.add_sub_cancel]; exact dvd_mul_left ..
  by_cases hh : UniversalOn G (m*(Δ+1)+k-k) Δ
  · have hx : isolatedCount Δ G ≤ k := by
      have he := divisible_needed hd hh
      omega
    rw [show mark (isolatedCount Δ G ≤ k) = 1 from if_pos hx]
    exact mark_one _
  rw [show mark (UniversalOn G (m*(Δ+1)+k-k) Δ) = 0 from if_neg hh]
  exact mark_nonneg _

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
