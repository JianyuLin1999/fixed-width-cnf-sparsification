import PivotSecondMoment

/-!
# Chebyshev estimate for the necessary obstruction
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


theorem centered (n Δ : ℕ) (p M : ℝ) :
    coin (pairs n) p (fun G => (missed Δ G - M)^2) =
      coin (pairs n) p (fun G => missed Δ G ^ 2) +
        ((-2*M)*averageMissed n Δ p + M^2) := by
  have he : (fun G : Host n => (missed Δ G - M)^2) = (fun G =>
      missed Δ G ^ 2 + ((-2*M)*missed Δ G + M^2)) := by funext G;ring
  rw [he,coin_plus,coin_plus,coin_factor,coin_fixed];rfl

theorem obstruction (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : 2*(Δ:ℝ) ≤ averageMissed n Δ p) (hh : 0 < averageMissed n Δ p)
    (hu : coin (pairs n) p (fun G => missed Δ G ^ 2) ≤ averageMissed n Δ p +
      x * averageMissed n Δ p ^ 2) :
    degreeSuccess n Δ p ≤ 4 * ((averageMissed n Δ p)⁻¹ + (x-1)) := by
  let M := averageMissed n Δ p
  have ht : 0 < M := hh
  have h (G : Host n) (_ : G ⊆ pairs n) :
      (M^2/4) * mark (AllDegree G Δ) ≤ (missed Δ G - M)^2 := by
    by_cases hg : AllDegree G Δ
    · rw [mark_true hg,mul_one]
      have h₁ := missed_le hg
      change 2*(Δ:ℝ) ≤ M at hm
      have h₂ : M/2 ≤ M - missed Δ G := by linarith
      linarith [pow_le_pow_left₀ (by positivity) h₂ 2]
    rw [mark_false hg,mul_zero]
    positivity
  have h₁ := coin_mono hp hp' h
  rw [coin_factor,centered] at h₁
  change M^2/4 * degreeSuccess n Δ p ≤ _ at h₁
  change degreeSuccess n Δ p ≤ 4 * (M⁻¹ + (x-1))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < M^2/4)
  refine h₁.trans ?_
  change coin _ _ _ ≤ M + x*M^2 at hu
  change _ + ((-2*M)*M + M^2) ≤ _
  field_simp
  nlinarith

end
end Flagship.Containers.Routing.Universality.Pivot
