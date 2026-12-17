import PivotPlan

/-!
# Upper limit from the matching-side supply and the one-density input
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


def SupplyAt (d : ℕ) (q : ℕ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧ ∀ b : ℕ,
    Tendsto (fun n => stockFailure n d b a (q n)) atTop (𝓝 0)

theorem from_supply (hΔ : 2 ≤ Δ) (hprep : Preparatory Δ)
    (p q : ℕ → ℝ) (hs : SupplyAt (Δ+1) q)
    (hp : ∀ᶠ n in atTop, 0 ≤ q n ∧
      q n + rate n (exponent (Δ+1) + margin (Δ+1)) ≤ p n ∧ p n ≤ 1) :
    Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 1) := by
  obtain ⟨a,ha,ha',ht⟩ := hs
  obtain ⟨D,b,hb⟩ := plan_exists hΔ hprep ha ha'
  have hu := (ht b).add slack_vanish
  rw [zero_add] at hu
  have h : Tendsto (fun n => coin (pairs n) (p n) (bad Δ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hp,eventually_gt_atTop (0:ℕ)] with n hh hn
      obtain ⟨h₁,h₂,h₃⟩ := hh
      have h₄ : 0 ≤ p n := (add_nonneg h₁ (rate_pos hn _).le).trans h₂
      change 0 ≤ coin _ _ _
      conv_lhs => rw [←coin_fixed (pairs n) (p n) 0]
      exact coin_mono h₄ h₃ fun _ _ => mark_nonneg _
    filter_upwards [hp,hb,eventually_gt_atTop (0:ℕ)] with n hh h hn
    exact transfer_bound hn h hh.1 hh.2.1 hh.2.2
  simpa only [degree_bad,sub_zero] using tendsto_const_nhds (x:=(1:ℝ)) |>.sub h

end
end Flagship.Containers.Routing.Universality.Pivot
