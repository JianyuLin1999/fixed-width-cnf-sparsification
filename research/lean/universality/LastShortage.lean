import LastCharge

/-!
# A supply for all fully covered stages of an independent trajectory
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}

def starved (n Δ : ℕ) :=
  mean (pairs n) fun R => mark (shortage Δ (Pin.sizeAt n Δ) R)

theorem starved_bound (hp : 0 ≤ p) (hu : p ≤ 1) (n Δ : ℕ) :
    starved n Δ ≤ (coin (pairs n) p fun B => mark (isolatedCount Δ B ≤ 0)) +
      deficitRate n Δ (Pin.sizeAt n Δ) p := by
  rw [starved,deficitRate,←trial_ordering p,←trial_base,←trial_add]
  refine trial_order hp hu fun B _ R hr hb => split_le ?_
  rintro ⟨G,hg,hc,hn⟩
  rcases hr.chain hg hb with h|h
  · exact .inl ((count_anti h Δ).trans hc)
  exact .inr ⟨G,hg,h,hc,hn⟩

theorem shortage_limit (hΔ : 2 ≤ Δ) (hi : HKMP Δ) :
    Tendsto (fun n => starved n Δ) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    refine Eventually.of_forall fun n => hy.trans_le ?_
    rw [←mean_const (pairs n) 0]
    exact mean_order fun _ _ => mark_nonneg _
  intro ε he
  obtain ⟨x,hx⟩ := ((lower_cut 0).eventually_lt_const he).exists
  obtain ⟨ha,ha'⟩ := breakPoint_range (show 3 ≤ Δ+1 by omega)
  have hh := (window_poisson hΔ x 0).add (deficit_limit hΔ hi ha ha' x)
  rw [add_zero] at hh
  filter_upwards [window_bounds hΔ x,hh.eventually_lt_const hx] with n hp hu
  exact (starved_bound hp.1 hp.2.2.1 n Δ).trans_lt hu

theorem free_cost :
    Tendsto (fun m => Pin.cost m (m+1)) atTop (𝓝 0) := by
  have h₁ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).add slack_vanish
  have h₂ := slack_vanish.add (h₁.comp (tendsto_add_atTop_nat 1))
  simpa only [Pin.cost,Pin.loss,comp_apply,add_zero] using h₂

theorem charged_limit (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (x : ℝ) (s : ℕ) :
    Tendsto (fun n => trial n (window n Δ x) (Twins.toll Δ s (fee Δ s n))) atTop (𝓝 0) := by
  refine toll_limit hΔ x s (fee Δ s) (fee_range Δ s) ?_
  intro η hη
  have ht := ((shortage_limit hΔ hi).add free_cost).comp (tendsto_sub_atTop_nat s)
  rw [add_zero] at ht
  filter_upwards [ht.eventually_le_const hη] with n hn
  intro S _
  refine le_trans ?_ hn
  simp only [comp_apply,starved]
  rw [←mean_const (pairs (n-s)) (Pin.cost (n-s) (n-s+1)),←mean_add]
  exact mean_order fun _ _ => min_le_right ..

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
