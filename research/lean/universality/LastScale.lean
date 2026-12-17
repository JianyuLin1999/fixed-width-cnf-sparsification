import LastSharp

/-!
# Uniform two-sided threshold and the role of the external factor theorem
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


def succeeds (n Δ k : ℕ) (p : ℝ) :=
  coin (pairs n) p (fun G => mark (UniversalOn G (n-k) Δ))

theorem below_all (hΔ : 2 ≤ Δ) (h : ℕ) (he : 0 < ε) (he' : ε < 1) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p ≤ (1-ε)*critical n Δ →
      ∀ k ≤ h, succeeds n Δ k p < a := by
  obtain ⟨x,hx⟩ := cdf_left (h+Δ) (half_pos ha)
  filter_upwards [separate hΔ he he' x 0,coverage_all hΔ (h+Δ) (half_pos ha)] with n hs hg
  intro p hp hu hc k hk
  have ht := hx (h+Δ) le_rfl _ ((hs p hp).1 hc)
  have hl := (abs_lt.mp (hg _ hp hu)).2
  have ha' : succeeds n Δ k p ≤ chanceLE n Δ (h+Δ) p := by
    apply coin_mono hp hu
    exact fun G _ => mark_order fun hG => (rough_needed hG).trans (by omega)
  linarith

theorem above_all (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ)
    (he : 0 < ε) (he' : ε < 1) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → (1+ε)*critical n Δ ≤ p →
      ∀ k ≤ h, 1-a < succeeds n Δ k p := by
  obtain ⟨y,hy⟩ := cdf_right (half_pos ha)
  filter_upwards [separate hΔ he he' 0 y,all_rates hΔ hi h (half_pos ha)] with n hs hg
  intro p hp hu hc k hk
  have ht := hy (Pivot.cutoff n k Δ) _ ((hs p hp).2 hc)
  rw [cdf,scaled,neg_sub] at ht
  have hl := (abs_lt.mp (hg _ hp hu k hk)).1
  unfold succeeds
  linarith

theorem sampling_threshold (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ) (he : 0 < ε) (he' : ε < 1)
    (p : ℕ → ℝ) (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p n ∧ p n ≤ 1) (m : ℕ → ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, m n ≤ h) :
    ((∀ᶠ n : ℕ in atTop, p n ≤ (1-ε)*critical n Δ) →
      Tendsto (fun n => succeeds n Δ (m n) (p n)) atTop (𝓝 0)) ∧
    ((∀ᶠ n : ℕ in atTop, (1+ε)*critical n Δ ≤ p n) →
      Tendsto (fun n => succeeds n Δ (m n) (p n)) atTop (𝓝 1)) := by
  constructor
  · intro hc
    apply tendsto_order.mpr
    constructor
    · intro y hy
      filter_upwards [hp] with n hn
      refine lt_of_lt_of_le hy ?_
      rw [← coin_fixed (pairs n) (p n) 0]
      exact coin_mono hn.1 hn.2 fun _ _ => mark_nonneg _
    · intro a ha
      filter_upwards [hp,hm,hc,below_all hΔ h he he' ha] with n hn h₁ h₂ h₃
      exact h₃ _ hn.1 hn.2 h₂ _ h₁
  · intro hc
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hp,hm,hc,above_all hΔ hi h he he' (sub_pos.mpr ha)] with n hn h₁ h₂ h₃
      simpa using h₃ _ hn.1 hn.2 h₂ _ h₁
    · intro y hy
      filter_upwards [hp] with n hn
      refine lt_of_le_of_lt ?_ hy
      rw [← coin_fixed (pairs n) (p n) 1]
      exact coin_mono hn.1 hn.2 fun _ _ => mark_one _


end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
