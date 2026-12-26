import RateCancel
import RateDesignCoefficient
import RateSixth

/-!
# The optimal lower stability coefficient has order six at zero
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

/-- Two universal constants for the lower coefficient. The first works on all
weighted graphs. No coefficient larger than the second works on all of them. -/
theorem lower_order (ht : 0 < t) (hs : t ≤ 1) :
    ValidLower t (shortConstant * t^6) ∧
      ∀ C, ValidLower t C → C ≤ t^6/18 := by
  constructor
  · intro V inst H G W w hr hw _ hc
    exact sixth_lower hr hw ht hs hc
  intro C h
  rcases le_total 0 C with hc|hc
  · linarith only [coefficient ht hc h,sixth_cancel ht]
  exact hc.trans (by positivity)

theorem two_orders (ht : 0 < t) (hs : t ≤ 1) :
    (ValidLower t (exp (-8)/3072000000000 * t^6) ∧
      ∀ C, ValidLower t C → C ≤ t^6/18) ∧
    (ValidUpper t (4*(t+t^2)) ∧ ∀ C, ValidUpper t C → (t+t^2)/45 ≤ C) :=
  ⟨lower_order ht hs,upper_order ht⟩

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
