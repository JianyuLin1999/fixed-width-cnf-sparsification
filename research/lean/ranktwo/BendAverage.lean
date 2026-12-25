import BendJoint
import BendInteger

/-!
# Expected charge for adjacent blocked points and degree deviations
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def mark (H : Graph V) (W : Finset V) (w : V → ℝ) (C : Finset V) :=
  (∑ i ∈ C, w i * |1 - deg H W w i|) + crossCost H C C w w

theorem mean_cross (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) :
    mean W w t (fun X => okay H X * crossCost H (blocked H W X) (blocked H W X) w w) =
    edgeSum H W w (fun i j => mean W w t (both H W i j)) := by
  simp_rw [←both_sum]
  unfold edgeSum
  rw [mean_sum W (fun i X => ∑ j ∈ adj H W i, w i*w j*both H W i j X)]
  refine sum_congr rfl fun i _ => ?_
  rw [mean_sum (adj H W i) (fun j X => w i*w j*both H W i j X)]
  exact sum_congr rfl fun j _ => Profile.times _ _ _ _ _

theorem mean_diag (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) :
    mean W w t (fun X => okay H X * ∑ i ∈ blocked H W X, w i * |1-deg H W w i|) =
    ∑ i ∈ W, w i*|1-deg H W w i| * mean W w t (both H W i i) := by
  simp only [blocked,sum_filter,Finset.mul_sum]
  rw [mean_sum W (fun i X => okay H X *
    if ¬Legal H (insert i X) then w i*|1-deg H W w i| else 0)]
  refine sum_congr rfl fun i hi => ?_
  rw [←Profile.times]
  exact mean_congr fun X _ => by
    by_cases h : Legal H (insert i X) <;> simp [both,blocked,h,hi,mul_comm]

theorem diagonal_lower (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2*K) (ht : 1/K ≤ t) (ht' : t ≤ K) (hK : 1 ≤ K)
    (hi : i ∈ W) :
    evidence K * survive H W w t * deg H W w i ≤ 4*mean W w t (both H W i i) := by
  have hp : 0 < K := by linarith
  have hh := joint_lower hr ho hw hd ht ht' hK hi hi
  have he : common H W w i i = deg H W w i :=
    sum_congr rfl fun _ hx => if_pos (adj_mem.mp hx).2
  rw [he] at hh
  have h := (Profile.safe hr.base ((show 0 ≤ 1/K by positivity).trans ht) (fun v _ => hw v)).1
  linarith only [hh,mul_nonneg (mul_pos (evidence_pos hp) h).le (paths_nn hw H W i i)]

theorem mean_mark (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2*K) (ht : 1/K ≤ t) (ht' : t ≤ K) (hK : 1 ≤ K) :
    evidence K * survive H W w t * defects H W w ≤
    4 * mean W w t (fun X => okay H X * mark H W w (blocked H W X)) := by
  simp only [mark,mul_add]
  rw [mean_add,mean_diag,mean_cross,defects,add_assoc,mul_add,mul_add 4]
  apply add_le_add
  · rw [dev,rowSum,Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (diagonal_lower hr ho hw hd ht ht' hK hi)
      (mul_nonneg (hw i).le (abs_nonneg (1-deg H W w i)))]
  simp only [edgeSum,←sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  linarith only [mul_le_mul_of_nonneg_left
    (joint_lower hr ho hw hd ht ht' hK hi (adj_sub _ _ _ hj)) (mul_pos (hw i) (hw j)).le]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
