import PowerSlack

/-!
# Spanning universality given the two external pre-embedding lemmas at m = n
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

/-- The joint conclusion needed from Lemmas 2.9 and 2.10 of arXiv:2612.11595v2.
Here m = n and the first-round exceptional fraction is the reciprocal of n^α.
The assumption concerns only integral prices after the first sample. -/
def Preparatory (Δ : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ b : ℕ → ℝ, (∀ᶠ n in atTop, 0 < b n ∧ b n ≤ 1) →
    Tendsto (fun n => prepError n Δ (factor α n) (b n)) atTop (𝓝 0)

theorem universal_nonnegative (hp : 0 ≤ p) (hp' : p ≤ 1) (n Δ : ℕ) (ρ : ℝ) :
    0 ≤ universalError n Δ ρ p := by
  unfold universalError
  conv_lhs => rw [←coin_fixed (pairs n) p 0]
  exact coin_mono hp hp' fun _ _ => mark_nonneg _

theorem spanning (hΔ : 2 ≤ Δ) (hρ : 1 ≤ ρ) (he : 0 < ε) (hprep : Preparatory Δ)
    (p : ℕ → ℝ) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1/ρ+ε) ≤ p n ∧ p n ≤ 1) :
    Tendsto (fun n => universalError n Δ ρ (p n)) atTop (𝓝 0) := by
  let α := ε/16
  have ha : 0 < α := by unfold α;positivity
  have hu : ∀ᶠ n in atTop, 2*strength ρ α n ≤ p n ∧ p n ≤ 1 := by
    filter_upwards [hp,split_eventually he ρ] with n hn hs
    exact ⟨hs.trans hn.1,hn.2⟩
  have h₁ := hprep α ha (strength ρ α) (by
    filter_upwards [hu,eventually_gt_atTop (0:ℕ)] with n hh hn
    have ht : 0 < strength ρ α n := by unfold strength; positivity
    exact ⟨ht,by linarith [hh.1,hh.2]⟩)
  have h₂ := h₁.add vanish
  rw [zero_add] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_
  · filter_upwards [hp,eventually_gt_atTop (0:ℕ)] with n hh hn
    exact universal_nonnegative (le_trans (by positivity) hh.1) hh.2 _ _ _
  filter_upwards [hu,eventually_gt_atTop (0:ℕ),(factor_grows ha).eventually_ge_atTop Δ,
    scale_eventually ha] with n hh hn hd hs
  exact finite_transfer hn (by omega) (by linarith) hd hs hh.1 hh.2

end
end Flagship.Containers.Routing.Universality
