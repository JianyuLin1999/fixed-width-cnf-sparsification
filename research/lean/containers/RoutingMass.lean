import Entropy
import UnionPolynomial

/-!
# Partition functions along a sequence of vertex decisions
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


def sectionMass (t : ℝ) (H : Graph V) (S W : Finset V) : ℝ :=
  downMass t (fun Y => Legal H (S ∪ Y)) W

def loss (t : ℝ) (H : Graph V) (W : Finset V) : ℝ :=
  Real.log (1+t) * W.card - Real.log (downMass t (Legal H) W)

omit [DecidableEq V] in
theorem posWeight (ht : 0 ≤ t) (P : Finset V → Prop) (Y : Finset V) :
    0 ≤ downWeight t P Y := by unfold downWeight; split <;> positivity

theorem at_least_one (ht : 0 ≤ t) (hS : Legal H S) (W : Finset V) :
    1 ≤ sectionMass t H S W := by
  let P := fun Y => Legal H (S ∪ Y)
  have hh : downWeight t P ∅ = 1 := by simp [downWeight, P, hS]
  rw [←hh]
  exact single_le_sum (fun Y _ => posWeight ht P Y) (mem_powerset.mpr (empty_subset _))

theorem initial_bound (ht : 0 ≤ t) (H : Graph V) (W : Finset V) :
    sectionMass t H ∅ W ≤ Real.exp (t*W.card) := by
  calc
    _ ≤ ∑ Y ∈ W.powerset, ∏ _ ∈ Y, t := by
      apply sum_le_sum
      intro Y _
      rw [prod_const]
      unfold downWeight
      split <;> first | exact le_rfl | positivity
    _ = (1+t)^W.card := by rw [←prod_one_add,prod_const]
    _ ≤ (Real.exp t)^W.card := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp t]
    _ = _ := by rw [mul_comm,Real.exp_nat_mul]

theorem no_decreases (ht : 0 ≤ t) (H : Graph V) (S W : Finset V) (v : V) :
    sectionMass t H S (W.erase v) ≤ sectionMass t H S W := by
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset v W))
    fun Y _ _ => posWeight ht _ Y

theorem yes_slice (hv : v ∈ W) (H : Graph V) (S : Finset V) (t : ℝ) :
    t * sectionMass t H (insert v S) (W.erase v) =
    ∑ Y ∈ W.powerset, if v ∈ Y then downWeight t (fun Y => Legal H (S ∪ Y)) Y else 0 := by
  let P := fun Y => Legal H (S ∪ Y)
  conv_rhs => rw [←insert_erase hv, sum_powerset_insert (notMem_erase v W)]
  rw [sum_eq_zero (s := (W.erase v).powerset) (f := fun Y =>
    if v ∈ Y then downWeight t P Y else 0) fun _ hy =>
    if_neg (fun h => notMem_erase v W (mem_powerset.mp hy h)), zero_add]
  unfold sectionMass downMass
  rw [mul_sum]
  apply sum_congr rfl
  intro Y hY
  have h : v ∉ Y := fun hm => notMem_erase v W (mem_powerset.mp hY hm)
  simp only [mem_insert_self, if_true, downWeight, insert_union, union_insert,
    card_insert_of_notMem h, pow_succ]
  split <;> ring

theorem sum_yes (H : Graph V) (S W : Finset V) (t : ℝ) :
    t * (∑ v ∈ W, sectionMass t H (insert v S) (W.erase v)) =
      downMoment t (fun Y => Legal H (S ∪ Y)) W := by
  rw [mul_sum]
  simp_rw [sum_congr (s₁ := W) rfl (fun v hv => yes_slice hv H S t)]
  rw [sum_comm]
  apply sum_congr rfl
  intro Y hY
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hY),
    sum_const,nsmul_eq_mul,mul_comm]

end
end Flagship.Containers.Routing
