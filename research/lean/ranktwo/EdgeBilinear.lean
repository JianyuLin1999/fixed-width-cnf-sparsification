import PairSparse

/-!
# Symmetry and the diagonal bound for the cost of remaining pairs
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def crossCost (H : Graph V) (U S : Finset V) (a b : V → ℝ) :=
  ∑ i ∈ U, a i * deg H S b i

theorem cross_symm (H : Graph V) (U S : Finset V) (a b : V → ℝ) :
    crossCost H U S a b = crossCost H S U b a := by
  unfold crossCost deg adj
  simp only [sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [pair_comm u v,mul_comm]

theorem cross_eq (H : Graph V) {a b f g : V → ℝ}
    (ha : ∀ v ∈ U, a v = f v) (hb : ∀ v ∈ S, b v = g v) :
    crossCost H U S a b = crossCost H U S f g :=
  sum_congr rfl fun i hi => congrArg₂ (· * ·) (ha i hi)
    (sum_congr rfl fun j hj => hb j (adj_sub H S i hj))

theorem degree_split (hc : C ⊆ W) (H : Graph V) (w : V → ℝ) (i : V) :
    deg H W w i = deg H (W \ C) w i + deg H C w i := by
  unfold deg adj
  simp only [sum_filter]
  exact (sum_sdiff hc).symm

theorem cross_split (hc : C ⊆ W) (H : Graph V) (w : V → ℝ) :
    crossCost H W W w w =
    crossCost H (W \ C) (W \ C) w w + 2 * crossCost H C (W \ C) w w +
      crossCost H C C w w := by
  have h : crossCost H W W w w = crossCost H (W \ C) W w w + crossCost H C W w w :=
    (sum_sdiff hc).symm
  rw [h]
  have he (U : Finset V) : crossCost H U W w w =
      crossCost H U (W \ C) w w + crossCost H U C w w := by
    simp only [crossCost,degree_split hc H w,mul_add,sum_add_distrib]
  rw [he,he,cross_symm H (W \ C) C]
  ring

theorem cross_total (hr : ranked H W 2) (ho : Loopless H) (w : V → ℝ) :
    crossCost H W W w w = 2*Fragments.price w H := by
  have hh := Pair.cap_total hr ho w
  unfold Capacity.value at hh
  simp only [Pair.cap_rows] at hh
  exact hh

theorem diagonal (hw : ∀ v, 0 < w v) (C : Finset V) (p : V → ℝ) :
    crossCost H C C (fun i => w i*p i) (fun i => w i*p i) ≤
    crossCost H C C (fun i => w i*p i^2) w := by
  let a := fun i => w i*p i
  let b := fun i => w i*p i^2
  have h : 2 * crossCost H C C a a ≤ crossCost H C C b w + crossCost H C C w b := by
    simp only [crossCost,deg,Finset.mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold a b
    linarith only [mul_nonneg (mul_pos (hw i) (hw j)).le (sq_nonneg (p i-p j))]
  rw [cross_symm H C C w b] at h
  exact (show crossCost H C C a a ≤ crossCost H C C b w by linarith only [h])

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
