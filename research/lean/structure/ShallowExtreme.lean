import ShallowFinite

/-!
# Exact local cost on a pivotal set of odd cardinality
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


namespace Example
variable {F G : Finset (ℕ × ℕ)}

theorem exact_cost (hn : 0 < n) (hq : 0 < q) (hu : q ≤ 1)
    (hm : 1 ≤ m*q) :
    kernel (fan n m) q w (root n) = w*((1+q/w)^n-1) := by
  unfold kernel
  have he : ∀ T ∈ (root n).powerset.erase ∅,
      fee q (fan n m) T / w^T.card = (q/w)^T.card := by
    intro T ht
    rw [full hn hq hu hm ht,div_pow]
  rw [sum_congr rfl he,power_sum,size]

theorem lower (d : ℕ) (hq : 0 < q) (hu : q ≤ 1)
    (hm : 1 ≤ m*q) (hw : 0 < w) :
    q*(1+d*q/w)*(root (2*d+1)).card ≤ kernel (fan (2*d+1) m) q w (root (2*d+1)) := by
  have h := two_layers (root (2*d+1)) (show 0 ≤ q/w by positivity)
  rw [size,choose_odd] at h
  rw [exact_cost (by omega) hq hu hm,size]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hw.le)
  push_cast
  field_simp
  exact le_of_eq (by ring)

/-- The antecedent is a test on a single pivotal set, with no averaging. -/
theorem required (d : ℕ) (hq : 0 < q) (hu : q ≤ 1) (hm : 1 ≤ m*q) (hw : 0 < w)
    (hc : 0 ≤ c) (hh : c*kernel (fan (2*d+1) m) q w
      (core (fan (2*d+1) m) (root (2*d+1))) ≤
      q*(core (fan (2*d+1) m) (root (2*d+1))).card) :
    c*(1+d*q/w) ≤ 1 := by
  rw [pivot (by omega)] at hh
  have h := (mul_le_mul_of_nonneg_left (lower d hq hu hm hw) hc).trans hh
  have hp : 0 < ((root (2*d+1)).card : ℝ) := by rw [size];positivity
  apply le_of_mul_le_mul_right _ (mul_pos hq hp)
  linarith only [h]

end Example

end
end Flagship.Containers.Routing.Traces
