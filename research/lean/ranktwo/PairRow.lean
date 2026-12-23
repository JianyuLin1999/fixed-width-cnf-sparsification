import PairSupport

/-!
# Allocation of one site's intensity among weighted columns
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Pair
variable {a b c d t u x y z : ℝ}

variable {I J : Type*} {R : Finset J} {b u v c : J → ℝ}

theorem row (ha : 0 < a) (hb : ∀ j ∈ R, 0 ≤ b j) (hu : ∀ j ∈ R, 0 ≤ u j)
    (hcap : ∀ j ∈ R, u j ≤ a) (htot : ∑ j ∈ R, b j * u j ≤ a)
    (hc : ∀ j ∈ R, 0 ≤ c j) :
    ∑ j ∈ R, b j * F (u j) (c j) ≤ F a (∑ j ∈ R, b j * c j) := by
  obtain ⟨r,k,hr,he,h⟩ := support ha (∑ j ∈ R, b j * c j)
  rw [← he]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left htot hr) _)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  apply (mul_le_mul_of_nonneg_left (h _ _ (hu j hj) (hcap j hj) (hc j hj)) (hb j hj)).trans
  exact le_of_eq (by ring)

theorem step (ha : 0 < a) (hb : ∀ j ∈ R, 0 ≤ b j) (hu : ∀ j ∈ R, 0 ≤ u j)
    (hcap : ∀ j ∈ R, u j ≤ a) (htot : ∑ j ∈ R, b j * u j ≤ a)
    (hv : ∀ j ∈ R, 0 ≤ v j) (hc : ∀ j ∈ R, 0 ≤ c j)
    (p : J → Prop) (hp : ∀ j ∈ R, ¬p j → u j = 0) :
    ∑ j ∈ R, b j * F (v j + u j) (c j) ≤
      (∑ j ∈ R, b j * F (v j) (c j)) +
      F a (∑ j ∈ R, b j * (if p j then c j - F (v j) (c j) else 0)) := by
  let d (j : J) := if p j then c j - F (v j) (c j) else 0
  have hd (j : J) (hj : j ∈ R) : 0 ≤ d j := by
    unfold d
    split
    · exact sub_nonneg.mpr (le_right (hv j hj) (hc j hj))
    · exact le_rfl
  apply le_trans _ (add_le_add_right (row ha hb hu hcap htot hd) _)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [←mul_add,add (hv j hj) _ (hu j hj)]
  by_cases h : p j
  · simp [d,h]
  · simp [hp j hj h]

end Pair
end
end Flagship.Containers.Routing
