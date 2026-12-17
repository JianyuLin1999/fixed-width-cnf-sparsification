import PivotMany

/-!
# The sharp multiplicative threshold for spanning bounded-degree universality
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


/-- Below a fixed smaller multiple of the clique isolation scale.
There are no matching or pre-embedding premises on this side. -/
theorem sharp_lower (hΔ : 2 ≤ Δ) (he : 0 < ε) (he' : ε < 1)
    (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1 ∧ p n ≤ (1-ε)*critical n Δ) :
    Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lower_error_vanish he Δ) ?_ ?_
  · filter_upwards [hp] with n h
    change 0 ≤ degreeSuccess n Δ (p n)
    conv_lhs => rw [←coin_fixed (pairs n) (p n) 0]
    exact coin_mono h.1 h.2.1 fun _ _ => mark_nonneg _
  filter_upwards [hp,eventually_ge_atTop (Δ+1),overlap_eventually hΔ,power_thin hΔ,
    (fade_zero Δ).eventually_le_const (by positivity : 0 < ε/4),
    (overlap_zero Δ).eventually_le_const (by norm_num : (0:ℝ) < 1),
    (factor_grows (by positivity : 0 < ε/2)).eventually_ge_atTop (2*(Δ:ℝ))]
    with n hp' hn h₁ h₂ h₃ h₄ h₅
  obtain ⟨hl,hu,hr⟩ := hp'
  have ht : p n ≤ critical n Δ := hr.trans
    (mul_le_of_le_one_left (crit_nn (by omega) _) (by linarith))
  obtain ⟨h₆,h₇⟩ := h₂ _ hl ht
  exact lower_finite hn hΔ he he' hl hu hr (h₁ _ hl ht) h₆ h₇ h₃ h₄ h₅

/-- A single graph has to contain every target simultaneously. Both
limits range over all integers, with no divisibility restriction. -/
theorem sharp_threshold (hΔ : 2 ≤ Δ) (he : 0 < ε) (he' : ε < 1)
    (hprep : Preparatory Δ) (hc : CouplingInput (Δ+1)) (hk : MatchingInput (Δ+1))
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
  exact sharp_upper hΔ he hprep hc hk p (by
    filter_upwards [hp,h] with n hn hh;exact ⟨hh,hn.2⟩)

end
end Flagship.Containers.Routing.Universality.Pivot
