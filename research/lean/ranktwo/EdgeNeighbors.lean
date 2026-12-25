import EdgeLedger
import EdgeOccupied

/-!
# The available-neighbour charge in graphs with triangles
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem legal_at (hr : ranked H W 2) (ho : Loopless H) (hx : Legal H X) (i : V) :
    Legal H (insert i X) ↔ Disjoint (adj H W i) X := by
  constructor
  · intro h
    refine disjoint_left.mpr fun j hj hh => ?_
    exact h _ (adj_mem.mp hj).2 (insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem hh)))
  intro h E he hs
  by_cases hi : i ∈ E
  · obtain ⟨j,hj,rfl⟩ := pair_of_mem hr ho he hi
    exact disjoint_left.mp h hj ((mem_insert.mp (hs (by simp : j ∈ ({i,j}:Finset V)))).resolve_left
      (distinct ho hj).symm)
  exact hx E he fun j hj => (mem_insert.mp (hs hj)).resolve_left (by rintro rfl; contradiction)

theorem room_eq (H : Graph V) (W X : Finset V) (w : V → ℝ) (i : V) :
    room H (adj H W i) w X = deg H (W \ blocked H W X) w i := by
  have he : adj H (W \ blocked H W X) i =
      (adj H W i).filter (fun j => Legal H (insert j X)) := by
    ext j
    simp [adj,blocked]
    tauto
  rw [deg,he,sum_filter]
  exact sum_congr rfl fun j _ => by simp [okay,mul_ite]

def difference (H : Graph V) (S : Finset V) (w : V → ℝ) (t : ℝ) (X : Finset V) :=
  (if Disjoint S X then room H S w X else 0) -
  (if Disjoint S X then 0 else okay H X * rate t (room H S w X))

theorem local_eq (hr : ranked H W 2) (ho : Loopless H) (X : Finset V) (w : V → ℝ) (t : ℝ) :
    okay H X * localGap H W w t (blocked H W X) =
      ∑ i ∈ W, w i * difference H (adj H W i) w t X := by
  by_cases hx : Legal H X
  · have he : W \ blocked H W X = W.filter (fun i => Legal H (insert i X)) := by
      ext i
      simp [blocked]
      tauto
    rw [okay,if_pos hx,one_mul,localGap,crossCost]
    conv_lhs => lhs; arg 1; rw [he]
    rw [sum_filter,blocked,sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Legal H (insert i X) <;>
      simp [difference,room_eq,←legal_at hr ho hx,hi,hx,okay,blocked]
  rw [okay,if_neg hx,zero_mul]
  symm
  exact sum_eq_zero fun _ _ => by simp [difference,room_none hx,okay,hx]

theorem local_mean (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ v, 0 < w v) (ht : 0 < t) :
    mean W w t (fun X => okay H X * localGap H W w t (blocked H W X)) ≤ 0 := by
  simp_rw [local_eq hr ho]
  rw [mean_sum W (fun i X => w i * difference H (adj H W i) w t X)]
  refine sum_nonpos fun i _ => ?_
  rw [Profile.times]
  apply mul_nonpos_of_nonneg_of_nonpos (hw i).le
  unfold difference
  rw [mean_sub]
  exact sub_nonpos.mpr (occupied hw ht (adj_sub H W i) H)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
