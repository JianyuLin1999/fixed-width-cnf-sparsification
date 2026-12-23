import SoftColors
import SoftSeparation

/-!
# The total cost of the partition
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem telescoping (k : ℕ) :
    ∑ j ∈ range k, overhead j = 32 - 32/((k:ℝ)+1) := by
  induction k with
  | zero => norm_num
  | succ i ih =>
    rw [sum_range_succ,ih,overhead,den]
    push_cast
    field_simp
    ring

def partOffer (H : Graph V) (f : Finset V → ℕ) (j : ℕ) : Offer V :=
  ⟨color H f j,1+overhead j,1/(1+overhead j)⟩

omit [DecidableEq V] in
theorem cost_bound (H : Graph V) (f : Finset V → ℕ) (r : ℕ) :
    budget (range (colors r)) (partOffer H f) ≤
      (height r:ℝ)-height (height r)+39 := by
  change ∑ j ∈ range (colors r), ((1:ℝ)+overhead j) ≤ _
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,telescoping]
  have hc : colors r + height (height r) ≤ height r+7 := by
    unfold colors startAt
    have := height_le_self (height r)
    omega
  have he : (colors r:ℝ)+height (height r) ≤ height r+7 := by exact_mod_cast hc
  linarith [show 0 ≤ 32/((colors r:ℝ)+1) by positivity]

omit [DecidableEq V] in
theorem unit_offer (H : Graph V) (f : Finset V → ℕ) (j : ℕ) :
    (partOffer H f j).weight = 1 := by
  have := positive_error j
  change (1+overhead j)*(1/(1+overhead j)) = 1
  exact mul_one_div_cancel (by positivity)

theorem full_payment {f : Finset V → ℕ} (hh : Colored H f r) (he : E ∈ H) :
    paid (range (colors r)) (partOffer H f) E = 1 := by
  have h₀ (j) : (partOffer H f j).value E =
      if j = f E then (1:ℝ) else 0 := by
    rw [Offer.value,unit_offer,one_mul]
    simp [partOffer,flag,color,he,eq_comm]
  unfold paid
  simp only [h₀]
  simp [mem_range.mpr (hh E he).1]

end
end Flagship.Containers.Routing.Soft.Families
