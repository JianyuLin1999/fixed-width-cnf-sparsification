import PivotSizes

/-!
# One host graph and the conditional failure bounds for every size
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


def stocked (G : Host n) (d b : ℕ) (a : ℝ) : Prop :=
  ∀ s ∈ grid n d b a, abundant G d s

def LinearReady (n Δ : ℕ) (ρ a u : ℝ) : Prop :=
  ∀ m : ℕ, a*n < (m:ℝ) → m ≤ n → ∃ p : ℝ,
    0 ≤ p ∧ p ≤ 1 ∧ universalError m Δ ρ p ≤ 1/2 ∧ Universality.scale n * p ≤ u

structure Plan (n d Δ D b : ℕ) (ρ α η a : ℝ) : Prop where
  param : Parameters n d Δ D b ρ α η
  steps : 2 ≤ b
  small : a ≤ 1/2
  base : ((n%d:ℕ):ℝ) ≤ a*n
  grows : ((Δ+1:ℕ):ℝ) ≤ factor (η/6) n
  logs : 32*Universality.scale n ≤ factor (η/6) n ^ 2
  prob : rate n (α+η) ≤ 1
  linear : LinearReady n Δ ρ a (rate n (α+η))

theorem per_size (hp : Plan n d Δ D b ρ α η a)
    (hg : stocked G d b a) (hm : possible n d m) :
    coin (pairs n) (rate n (α+η)) (lossAt G d Δ ρ m) ≤ room (Universality.scale n) := by
  obtain ⟨hx,t,ht⟩ := hm
  have ha := hg _ (grid_base hp.base b)
  rcases le_or_gt (m:ℝ) (a*n) with hl|hl
  · have h₀ : 2*m ≤ n := by
      have h : 2*(m:ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg (α:=ℝ) n)]
      exact_mod_cast h
    obtain ⟨s,hs,h⟩ := grid_pick hp.param.size hp.steps ht hl
    exact small_loss hp.param hx ht h₀ ha h (hg _ hs) hp.grows hp.logs hp.prob
  obtain ⟨W,hW,hc⟩ := any_size hp.param.size ha ht
  obtain ⟨p,h₁,h₂,h₃,h₄⟩ := hp.linear m hl (by omega)
  exact large_loss h₁ h₂ hx hW hc h₃ h₄ hp.prob

end
end Flagship.Containers.Routing.Universality.Pivot
