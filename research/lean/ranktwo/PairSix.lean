import PairSaturation
import PairUniform

/-!
# The six-cycle at cost three halves
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
namespace Six
open Precision Precision.Dyad Profile Real
variable {t : ℝ}

def left : Finset (Fin 6) := {0,1,2}
def right : Finset (Fin 6) := {3,4,5}
def cycle : Graph (Fin 6) := {{0,4},{0,5},{1,3},{1,5},{2,3},{2,4}}
def rows (X : Finset (Fin 6)) :=
  right.filter fun j => ∃ i ∈ X, ({i,j} : Finset (Fin 6)) ∈ cycle

theorem bipartition : Cross cycle left right := by
  unfold Cross
  decide

theorem bill : Costly cycle (fun _ => 1/2) (3/2) := by
  have hr : ranked cycle (left ∪ right) 2 := by
    unfold ranked
    decide
  have ho : Loopless cycle := by unfold Loopless; decide
  have hd (v : Fin 6) (_ : v ∈ left ∪ right) :
      deg cycle (left ∪ right) (fun _ => 1/2) v ≤ 1 := by
    have hc : ∀ i, (adj cycle (left ∪ right) i).card = 2 := by decide
    norm_num [deg,hc]
  have he : price (fun _ => 1/2) cycle = 3/2 := by
    have hc : ∀ E ∈ cycle, E.card = 2 := by decide
    have hn : cycle.card = 6 := by decide
    unfold price
    simp only [prod_const,Finset.sum_congr rfl (fun E he =>
      congrArg ((1/2:ℝ)^·) (hc E he)),sum_const,nsmul_eq_mul,hn]
    norm_num
  rw [←he]
  exact saturated hr ho (by norm_num) hd

theorem right_law (X : Finset (Fin 6)) (t : ℝ) :
    mean right (fun _ => 1/2) t
      (fun Y => if avoids (fun i j => ({i,j} : Finset (Fin 6)) ∈ cycle) X Y then 1 else 0) =
      exp (-(t/2)) ^ (rows X).card := by
  rw [second_side,tilt]
  have he : (∑ j ∈ right, 1/2 * (if touch (fun i k => ({i,k} : Finset (Fin 6)) ∈ cycle) X j
      then t else 0)) = ∑ _j ∈ rows X, t/2 := by
    rw [rows,sum_filter]
    apply sum_congr rfl
    intro j _
    unfold touch
    split_ifs <;> ring
  rw [he,sum_const,nsmul_eq_mul,←exp_nat_mul,mul_neg]

end Six

end
end Flagship.Containers.Routing.Pair
