import OrderEarly

/-!
# Bernoulli consequence of the ordinary clique-factor hitting theorem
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

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

def ordinary (Δ : ℕ) (R : Finset (Host n)) : Prop :=
  ∃ G ∈ R, isolatedCount Δ G ≤ 0 ∧ ¬available G (Δ+1) ∅

def ordinaryRate (n Δ : ℕ) := mean (pairs n) fun R => mark (ordinary Δ R)

/-- The sole external input for the process. It concerns just the ordinary clique factor,
and just at divisible orders. -/
def HKMP (Δ : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Δ+1 ∣ n → ordinaryRate n Δ ≤ ε

theorem split_le {A B C : Prop} (h : A → B ∨ C) :
    mark A ≤ mark B + mark C := by
  refine (mark_order h).trans ?_
  by_cases hb : B <;> by_cases hc : C <;> simp [mark,hb,hc]

theorem ordinary_prefix (n Δ : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    factorFailure n (Δ+1) p ≤ missing n Δ p + ordinaryRate n Δ := by
  rw [factorFailure,missing,ordinaryRate,←coin_early _ p,←coin_plus]
  apply coin_mono hp hu
  intro B hb
  rw [←mean_const (pairs n) (mark (¬available B (Δ+1) ∅)),
      ←mean_const (pairs n) (mark (¬isolatedCount Δ B ≤ 0)),←mean_add]
  apply mean_order
  intro P hp'
  exact split_le fun h => or_iff_not_imp_left.mpr fun hi =>
    ⟨B,hp'.includes hb,not_not.mp hi,h⟩

theorem HKMP.toFactor (hi : HKMP Δ) : FactorInput Δ := by
  intro ε he
  filter_upwards [hi ε he] with n hn hd p hp hu
  exact le_trans (ordinary_prefix n Δ hp hu) (add_le_add_right (hn hd) _)

theorem HKMP.probability (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (x : ℝ) :
    Tendsto (fun m : ℕ => degreeSuccess (m*(Δ+1)) Δ (window (m*(Δ+1)) Δ x))
      atTop (𝓝 (Real.exp (-Real.exp (-x)))) :=
  divisible_window hΔ hi.toFactor x

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
