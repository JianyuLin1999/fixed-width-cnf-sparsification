import PivotAverage

/-!
# Bypassing an arbitrary low-cost family of tests
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem half_budget (hb : 0 < b) (hd : 0 < d) : budget b d / 2 ≤ 1 := by
  have hp : (0:ℝ) < 256*(b:ℝ)*d*d := by positivity
  have hu : (1:ℝ) ≤ (b:ℝ)*d*d := by
    exact_mod_cast (show 1 ≤ b*d*d from Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [budget,div_le_iff₀ (by norm_num),inv_eq_one_div,div_le_iff₀ hp]
  linarith

structure Parameters (n d Δ D b : ℕ) (ρ α η : ℝ) : Prop where
  size : 0 < d
  spacing : 0 < b
  radiusBound : 96*breadth Δ D ≤ b
  depth : 0 < D
  spare : 2 ≤ (D:ℝ)*η
  density : 0 < ρ
  gap : 1/ρ = α+4*η
  saving : overhead Δ * rate n η ≤ budget b d/2

theorem escape (hp : Parameters n d Δ D b ρ α η)
    (hx : 0 < m) (hm : m + t*d = n) (hm' : 2*m ≤ n)
    (ha : abundant G d (n%d)) (hs : fits d b m s) (hu : abundant G d s)
    (hj : J ⊆ pairs m) (hd : Deg J Δ)
    (hl : Valid L) (ho : ∀ C ∈ L, One C ρ)
    (hc : Routing.bill (rate n (α+2*η)) L ≤ m) :
    ∃ W, available G d W ∧ W.card = m ∧ ∃ f : Fin n → Fin m, Set.InjOn f W ∧
       ∀ C ∈ L, vertices C ⊆ W → ¬respects C J f := by
  have h₁ := budget_pos hp.spacing hp.size
  have h₂ := average_bill (by omega) hx hs.1 hp.depth hp.spare hp.density hp.gap
    (half_budget hp.spacing hp.size) hp.saving hl ho
  obtain ⟨U,hU,hcU,hT⟩ := low_sample (hs.1.trans (by omega)) hu h₁.le
    (h₂.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
  rw [←hcU] at hs
  exact extend_sample hp.size hp.spacing hp.radiusBound hx hm hm' ha hU hs hj hd hl hT

end
end Flagship.Containers.Routing.Universality.Pivot
