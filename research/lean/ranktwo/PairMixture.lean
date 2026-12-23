import PairRow

/-!
# One Bernoulli choice with incident columns
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Pair
variable {a b c d t u x y z : ℝ}

variable {I J : Type*} {R : Finset J} {b u v c : J → ℝ}

theorem mixture (ha : 0 < a) (hb : ∀ j ∈ R, 0 ≤ b j) (hu : ∀ j ∈ R, 0 ≤ u j)
    (hcap : ∀ j ∈ R, u j ≤ a) (htot : ∑ j ∈ R, b j * u j ≤ a)
    (hv : ∀ j ∈ R, 0 ≤ v j) (hc : ∀ j ∈ R, 0 ≤ c j)
    (p : J → Prop) (hp : ∀ j ∈ R, ¬p j → u j = 0) :
    Real.exp (-a) * Real.exp (-(∑ j ∈ R, b j * F (v j) (c j))) +
      chance a * (Real.exp (-(∑ j ∈ R, b j * (if p j then c j else 0))) *
        Real.exp (-(∑ j ∈ R, b j * F (v j) (if p j then 0 else c j)))) ≤
      Real.exp (-(∑ j ∈ R, b j * F (v j + u j) (c j))) := by
  let d (j : J) := if p j then c j - F (v j) (c j) else 0
  have he :
      (∑ j ∈ R, b j * (if p j then c j else 0)) +
        (∑ j ∈ R, b j * F (v j) (if p j then 0 else c j)) =
      (∑ j ∈ R, b j * F (v j) (c j)) + ∑ j ∈ R, b j * d j := by
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    by_cases h : p j <;> simp [d,h]
    ring
  apply le_trans _ (Real.exp_le_exp.mpr (neg_le_neg (step ha hb hu hcap htot hv hc p hp)))
  rw [← Real.exp_add (-(∑ j ∈ R, b j * (if p j then c j else 0))),←neg_add,he,neg_add,Real.exp_add,neg_add,Real.exp_add,law ha.le]
  exact le_of_eq (by ring)

end Pair
end
end Flagship.Containers.Routing
