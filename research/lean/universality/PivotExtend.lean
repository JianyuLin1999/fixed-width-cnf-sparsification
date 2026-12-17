import PivotBudget

/-!
# Extending a low-price sample to an available embedding avoiding the cover
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem extend_sample (hd : 0 < d) (hb : 0 < b) (hc : 96*breadth Δ D ≤ b)
    (hp : 0 < m) (hm : m + t*d = n) (hm' : 2*m ≤ n) (ha : abundant G d (n%d))
    (hu : available G d U) (hs : fits d b m U.card)
    (hj : J ⊆ pairs m) (hj' : Deg J Δ) (hl : Valid L)
    (ht : total m Δ (trial D U L) ≤ budget b d * m) :
    ∃ W, available G d W ∧ W.card = m ∧ ∃ f : Fin n → Fin m, Set.InjOn f W ∧
       ∀ C ∈ L, vertices C ⊆ W → ¬respects C J f := by
  obtain ⟨W,hW,h₁,h₂,h₃⟩ := sample_repair (by omega) hd hb hm hm' ha hu hs ht
  have h₀ : (b:ℝ) * (W \ U).card ≤ 3*m := by exact_mod_cast h₃
  have h₄ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (W \ U).card)
  exact ⟨W,hW,h₁,avoid_after_repair hp h₁ hj hj' hl h₂ (budget_le hb hd ht).1 (by linarith)⟩

end
end Flagship.Containers.Routing.Universality.Pivot
