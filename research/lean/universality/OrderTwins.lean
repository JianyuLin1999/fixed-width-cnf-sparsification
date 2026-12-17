import OrderFresh

/-!
# Selection with a twin test and no independence assumption on the selected statistic
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

variable {f₀ g g' : Finset V → ℝ}

theorem twin_identity (ha : A ⊆ W) (hb : B ⊆ W) (hg : blind A g')
    (he : fresh A p g = fresh B p g') :
    (coin W p fun X => fresh A p g X * fresh A p g X) =
      coin W p fun X => g X * g' X := by
  conv_lhs => arg 3; ext X; rhs; rw [he]
  have ht : blind B (fresh A p g) := he.symm ▸ fresh_blind B p g'
  rw [refresh_left hb p ht]
  simpa only [mul_comm] using refresh_left (g:=g) ha p hg

theorem twin_cost (hp : 0 ≤ p) (hu : p ≤ 1) (ha : A ⊆ W) (hb : B ⊆ W)
    (hf : blind A f₀) (hf' : ∀ X ⊆ W, f₀ X * f₀ X ≤ f₀ X)
    (hg : blind A g') (he : fresh A p g = fresh B p g') (a : ℝ) :
    2 * a * (coin W p fun X => f₀ X * g X) ≤
      coin W p f₀ + a^2 * (coin W p fun X => g X * g' X) := by
  rw [←refresh_left ha p hf,←twin_identity ha hb hg he,←coin_factor,←coin_factor,←coin_plus]
  exact coin_mono hp hu fun X hx => by
    nlinarith only [sq_nonneg (f₀ X - a * fresh A p g X),hf' X hx]

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
