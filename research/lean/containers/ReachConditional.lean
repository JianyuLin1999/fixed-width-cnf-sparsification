import ReachMoment

/-!
# Closed-form lower bound under an arbitrary legality constraint
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

open Universality.Pivot
namespace Reach



def loadSum (A H : Graph V) (W : Finset V) (t : ℝ) (X : Finset V) : ℝ :=
  ∑ F ∈ A, chance t^F.card * Z H W t (X ∪ F)

theorem tally_law (ha : ∀ F ∈ A, F ⊆ W) (H : Graph V) (t : ℝ) (X : Finset V) :
    law W t (fun Y => tally A Y * okay H (X ∪ Y)) = loadSum A H W t X := by
  simp only [tally,sum_mul]
  let f := fun F Y => mark (F ⊆ Y) * okay H (X ∪ Y)
  rw [law_sum A f,loadSum]
  refine sum_congr rfl fun F hf => ?_
  rw [←pin_legal (ha F hf)]
  exact law_congr (fun Y _ => by by_cases h : F ⊆ Y <;> simp [f,mark,h]) t

theorem damp_lower (ht : 0 ≤ t) (hb : 0 ≤ β)
    (ha : ∀ F ∈ A, F ⊆ W) (hc : loadSum A H W t X ≤ x * Z H W t X) :
    Real.exp (-β*x)*Z H W t X ≤ law W t (damp A β) := by
  let P := fun Y => okay H (X ∪ Y)
  let c := Real.exp (-β*x)
  have h₁ : (c*(1+β*x))*Z H W t X + (-c*β)*loadSum A H W t X ≤ law W t (damp A β) := by
    rw [←tally_law ha,Z,←law_pair]
    refine law_mono ht fun Y _ => ?_
    by_cases hy : Legal H (X ∪ Y)
    · simp only [okay,if_pos hy,mul_one]
      have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β*x-β*tally A Y))
        (Real.exp_pos (-β*x)).le
      rw [←Real.exp_add,show -β*x+(β*x-β*tally A Y) = -β*tally A Y by ring] at hl
      unfold damp c
      linarith
    · simp [okay,hy,damp,(Real.exp_pos _).le]
  have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg (show 0 ≤ c from (Real.exp_pos _).le) hb)
  change c * Z H W t X ≤ _
  linarith


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
