import LiftPlan

/-!
# Sharp universality from the qualitative clique-factor threshold alone on the matching side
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


/-- Given the one-density preparatory lemmas and the ordinary qualitative
upper threshold for a clique factor on divisible orders, there is no further
input for the sharp upper bound on all orders. -/
theorem qualitative_upper (hΔ : 2 ≤ Δ) (he : 0 < ε) (hprep : Preparatory Δ)
    (hc : CliqueInput Δ)
    (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, (1+ε)*critical n Δ ≤ p n ∧ p n ≤ 1) :
    Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 1) := by
  let q := fun n => firstRate n Δ ε
  have hs : ∀ᶠ n in atTop, 0 ≤ q n ∧
      q n + rate n (exponent (Δ+1) + margin (Δ+1)) ≤ p n ∧ p n ≤ 1 := by
    filter_upwards [hp,spare_rate hΔ he,eventually_gt_atTop (0:ℕ)] with n hh hs hn
    exact ⟨mul_nonneg (by positivity) (crit_nn hn _),hs.trans hh.1,hh.2⟩
  obtain ⟨hx,hx'⟩ := breakPoint_range (show 3 ≤ Δ+1 by omega)
  obtain ⟨D,b,hb⟩ := sublinear_plan hΔ hprep
  have ht := single_supply hΔ he hx hx' hc
  have hu := (ht b).add slack_vanish
  rw [zero_add] at hu
  have h : Tendsto (fun n => coin (pairs n) (p n) (bad Δ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with n hh hn
      obtain ⟨h₁,h₂,h₃⟩ := hh
      have h₄ : 0 ≤ p n := (add_nonneg h₁ (rate_pos hn _).le).trans h₂
      change 0 ≤ coin _ _ _
      conv_lhs => rw [←coin_fixed (pairs n) (p n) 0]
      exact coin_mono h₄ h₃ fun _ _ => mark_nonneg _
    filter_upwards [hs,hb,eventually_gt_atTop (0:ℕ)] with n hh h hn
    exact transfer_bound hn h hh.1 hh.2.1 hh.2.2
  simpa only [degree_bad,sub_zero] using tendsto_const_nhds (x:=(1:ℝ)) |>.sub h


/-- A single graph has to contain every target simultaneously. Both
limits range over all integers, with no divisibility restriction. -/
theorem qualitative_threshold (hΔ : 2 ≤ Δ) (he : 0 < ε) (he' : ε < 1)
    (hprep : Preparatory Δ) (hc : CliqueInput Δ)
    (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) :
    ((∀ᶠ n in atTop, p n ≤ (1-ε)*critical n Δ) →
      Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 0)) ∧
    ((∀ᶠ n in atTop, (1+ε)*critical n Δ ≤ p n) →
      Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 1)) := by
  constructor
  · intro h
    exact sharp_lower hΔ he he' p (by
      filter_upwards [hp,h] with n hn hh;exact ⟨hn.1,hn.2,hh⟩)
  intro h
  exact qualitative_upper hΔ he hprep hc p (by
    filter_upwards [hp,h] with n hn hh;exact ⟨hh,hn.2⟩)


end
end Flagship.Containers.Routing.Universality.Pivot
