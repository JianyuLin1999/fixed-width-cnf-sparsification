import LogRankQuestion

/-!
# Section sums with one activity for each vertex
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def part (w : V → ℝ) (t : ℝ) (H : Graph V) (S W : Finset V) : ℝ :=
  ∑ X ∈ W.powerset, Profile.line w t X * okay H (S ∪ X)

theorem part_nn (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (H : Graph V) (S W : Finset V) :
    0 ≤ part w t H S W := by
  apply sum_nonneg
  intro X hx
  exact mul_nonneg (Profile.line_nn ht.le (fun i _ => hw i) (mem_powerset.mp hx))
    (by unfold okay; split <;> norm_num)

theorem part_pos (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hs : Legal H S) (W : Finset V) :
    0 < part w t H S W := by
  refine sum_pos' (fun X hx =>
    mul_nonneg (Profile.line_nn ht.le (fun i _ => hw i) (mem_powerset.mp hx))
      (by unfold okay; split <;> norm_num)) ?_
  exact ⟨∅,mem_powerset.mpr (empty_subset _),by simp [Profile.line,okay,hs]⟩

theorem part_mono (hw : ∀ i, 0 ≤ w i) (ht : 0 < t)
    (h : S ⊆ T) (H : Graph V) (W : Finset V) : part w t H T W ≤ part w t H S W := by
  apply sum_le_sum
  intro X hx
  apply mul_le_mul_of_nonneg_left _
    (Profile.line_nn ht.le (fun i _ => hw i) (mem_powerset.mp hx))
  unfold okay
  split
  · next hl => rw [if_pos (hl.mono (union_subset_union_left h))]
  split <;> norm_num

theorem part_insert (hv : v ∉ W) (w : V → ℝ) (t : ℝ) (H : Graph V) (S : Finset V) :
    part w t H S (insert v W) =
      part w t H S W + odds (t*w v)*part w t H (insert v S) W := by
  unfold part
  rw [sum_powerset_insert hv,mul_sum]
  congr 1
  refine sum_congr rfl fun X hx => ?_
  rw [Profile.line,Profile.line,prod_insert (fun h => hv (mem_powerset.mp hx h)),
    union_insert,insert_union,mul_assoc]

theorem part_erase (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hv : v ∈ A) (H : Graph V)
    (S : Finset V) : part w t H S (A.erase v) ≤ part w t H S A := by
  conv_rhs => rw [←insert_erase hv,part_insert (notMem_erase _ _)]
  exact le_add_of_nonneg_right (mul_nonneg (odds_nonneg (mul_nonneg ht.le (hw v)))
    (part_nn hw ht _ _ _))

end
end Flagship.Containers.Routing.WeightedCells
