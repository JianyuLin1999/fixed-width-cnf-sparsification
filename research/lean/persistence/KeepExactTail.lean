import KeepOrdering

/-!
# Exact comparison at specified vertex weights and strictness on a missing top face
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

variable {L : Finset V → Prop}

def leafFactor (q : V → ℝ) (W : Finset V) :=
  tail (fun _ => True) q W / elementary q W 2

omit [DecidableEq V] in
theorem all_faces (q : V → ℝ) (W : Finset V) (j : ℕ) :
    faceMass (fun _ => True) q W j = elementary q W j := by
  simp [faceMass,faces,elementary]

omit [DecidableEq V] in
theorem layer_order (hl : closedUnder L) (hq : ∀ v, 0 < q v) (hj : j ∈ range (W.card+1)) :
    (if 2 ≤ j then faceMass L q W j else 0) * elementary q W 2 ≤
    (if 2 ≤ j then faceMass (fun _ => True) q W j else 0) * faceMass L q W 2 := by
  by_cases h : 2 ≤ j
  · rw [if_pos h,if_pos h,all_faces]
    exact ordered_between hl hq h (Nat.le_of_lt_succ (mem_range.mp hj))
  simp [h]

omit [DecidableEq V] in
theorem given_weights (hl : closedUnder L) (hq : ∀ v, 0 < q v) (hw : 2 ≤ W.card) :
    tail L q W ≤ leafFactor q W * faceMass L q W 2 := by
  rw [leafFactor,div_mul_eq_mul_div,le_div_iff₀ (elementary_pos hq hw),
    tail_eq,tail_eq,sum_mul,sum_mul]
  exact sum_le_sum fun _ hj => layer_order hl hq hj

omit [DecidableEq V] in
theorem proper_weights (hl : closedUnder L) (hq : ∀ v, 0 < q v) (hw : 2 ≤ W.card)
    (hp : 0 < faceMass L q W 2) (hn : ¬L W) :
    tail L q W < leafFactor q W * faceMass L q W 2 := by
  rw [leafFactor,div_mul_eq_mul_div,lt_div_iff₀ (elementary_pos hq hw),
    tail_eq,tail_eq,sum_mul,sum_mul]
  refine sum_lt_sum (fun _ hj => layer_order hl hq hj) ⟨W.card,mem_range.mpr (by omega),?_⟩
  have he : faceMass L q W W.card = 0 := by simp [yes_mass,powersetCard_self,yes,hn]
  rw [if_pos hw,if_pos hw,he,zero_mul,all_faces]
  exact mul_pos (elementary_pos hq le_rfl) hp

end
end Flagship.Containers.Routing.Persistence
