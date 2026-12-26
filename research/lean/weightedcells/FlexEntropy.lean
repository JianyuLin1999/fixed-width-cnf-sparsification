import FlexMass

/-!
# A local entropy bound with unequal activities
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def incident (w : V → ℝ) (t : ℝ) (H : Graph V) (S W : Finset V) (v : V) :=
  (t*w v)*exp (t*w v)*part w t H (insert v S) (W.erase v)

theorem incident_step (hv : v ∉ W) (w : V → ℝ) (t : ℝ) (H : Graph V) (S : Finset V) :
    (∑ i ∈ insert v W, incident w t H S (insert v W) i) =
      (t*w v)*exp (t*w v)*part w t H (insert v S) W +
      ((∑ i ∈ W, incident w t H S W i)
        + odds (t*w v)*∑ i ∈ W, incident w t H (insert v S) W i) := by
  rw [sum_insert hv,mul_sum,←sum_add_distrib]
  congr 1
  · simp only [incident,erase_insert hv]
  refine sum_congr rfl fun i hi => ?_
  have hne : v ≠ i := ne_of_mem_of_not_mem hi hv |>.symm
  unfold incident
  rw [erase_insert_of_ne hne,part_insert (fun h => hv (mem_erase.mp h).2),
    insert_comm i v]
  ring

theorem entropy (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (H : Graph V) (S W : Finset V) :
    (∑ i ∈ W, incident w t H S W i) ≤ part w t H S W * log (part w t H S W) := by
  induction W using Finset.induction_on generalizing S with
  | empty =>
    by_cases hs : Legal H S <;> simp [part,Profile.line,okay,hs]
  | @insert i W hi ih =>
    have ho := odds_nonneg (mul_nonneg ht.le (hw i))
    have hu := entropy_step (part_nn hw ht H (insert i S) W)
      (part_mono hw ht (subset_insert _ _) H W) ho
    rw [odds_one,log_exp] at hu
    rw [incident_step hi,part_insert hi]
    linarith only [hu,ih S,mul_le_mul_of_nonneg_left (ih (insert i S)) ho]

end
end Flagship.Containers.Routing.WeightedCells
