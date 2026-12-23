import BlockRestrict

/-!
# Mass carried by one vertex and the cost of conditioning
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

namespace Family
variable (T : Family V k)

def atom (R : Finset V) := T.saved.mult * (product (fun _ => scalar k) R * T.reward R)

def part (R : Finset V) (v : V) := if v ∈ R then T.atom R else 0

def load (v : V) := ∑ R ∈ T.sets, T.part R v

def joint (v u : V) := ∑ R ∈ T.sets, if v ∈ R then T.part R u else 0

theorem sum_atom : (∑ R ∈ T.sets, T.atom R) = T.total := by
  rw [total,mass,mul_sum]
  rfl

theorem atom_nn (R : Finset V) : 0 ≤ T.atom R :=
  mul_nonneg T.saved.nn (mul_nonneg (Rounding.product_nn
    (fun _ => activity_nn (by norm_num) (by norm_num) k) R) (T.pos R))

theorem part_nn (R : Finset V) (v : V) : 0 ≤ T.part R v := by
  unfold part
  split
  · exact T.atom_nn R
  exact le_rfl

theorem load_nn (v : V) : 0 ≤ T.load v :=
  sum_nonneg fun R _ => T.part_nn R v

theorem cost_no (hv : v ∈ T.free) : (T.no hv).total + T.load v = T.total := by
  have h := sum_filter_add_sum_filter_not T.sets (fun R => v ∈ R) T.atom
  rw [T.sum_atom] at h
  rw [load,add_comm]
  simp only [part,←sum_filter]
  refine Eq.trans ?_ h
  rw [total,mass,mul_sum]
  rfl

theorem cost_yes (hv : v ∈ T.free) : scalar k * (T.yes hv).total = T.load v := by
  have h : T.total = (T.no hv).total + scalar k * (T.yes hv).total := by
    rw [total,separate T.sets _ _ v,mul_add,mul_left_comm _ (scalar k)]
    rfl
  exact add_left_cancel (h.symm.trans (T.cost_no hv).symm)

theorem value_split (hv : v ∈ T.free) :
    (T.no hv).value + (T.yes hv).value = 2 * T.value := by
  rw [value,value,value,expose_erase (mem_sdiff.mp hv).1]
  change mean (T.ground.erase v) _ T.payoff + mean (T.ground.erase v) _ (addBack v T.payoff) = _
  unfold addBack
  ring

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal
