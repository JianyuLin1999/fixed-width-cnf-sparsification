import RateUpperOrder

/-!
# A short-time mark estimate with a fixed degree ceiling
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def shortEvidence (K : ℝ) := exp (-8) * ((1/K)^2/2)

theorem shortEvidence_pos (hK : 0 < K) : 0 < shortEvidence K := by
  unfold shortEvidence
  positivity

theorem short_witness {l₀ r₀ : V} (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2) (ht : 1/K ≤ t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    (hi : i ∈ W) (hj : j ∈ W) (hl : l₀ ∈ adj H W i) (hu : r₀ ∈ adj H W j) :
    shortEvidence K * survive H W w t * witness H w l₀ r₀ ≤
      mean W w t (traceOn H (hood H W i j) {l₀,r₀}) := by
  have hk : 0 < K := by linarith
  have hp := lt_of_lt_of_le (show 0 < 1/K by positivity) ht
  by_cases h : ({l₀,r₀} : Finset V) ∈ H
  · have hn : l₀ ≠ r₀ := by rintro rfl; exact ho l₀ (by simpa using h)
    rw [witness,if_neg hn,if_pos h,add_zero,mul_zero,←Profile.fixed W w t 0]
    exact Profile.monotone hp.le (fun v _ => (hw v).le) fun _ _ => trace_nn _ _ _ _
  rw [witness,if_neg h,shortEvidence]
  refine le_trans ?_ (forced_pair (K:=1) hr ho hw (by simpa using hd) hp ht' hi hj hl hu h)
  rw [one_pow,mul_one]
  have hs := (Profile.safe hr.base hp.le (fun i _ => hw i)).1
  linarith only [mul_le_mul_of_nonneg_left (line_two hw ht hK l₀ r₀)
    (mul_pos (exp_pos (-8)) hs).le]

theorem short_joint (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2) (ht : 1/K ≤ t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    (hi : i ∈ W) (hj : j ∈ W) :
    shortEvidence K * survive H W w t * (common H W w i j + openPaths H W w i j) ≤
      4*mean W w t (both H W i j) := by
  have hk : 0 < K := by linarith
  have hp := le_trans (show 0 ≤ 1/K by positivity) ht
  rw [←witness_sum]
  let F := fun x y => traceOn H (hood H W i j) {x,y}
  have h (X) (_ : X ⊆ W) :
      (∑ x ∈ adj H W i, ∑ y ∈ adj H W j, F x y X) ≤ 4*both H W i j X :=
    multiplicity hr.base _ _ X
  have hs := Profile.monotone hp (fun v _ => (hw v).le) h
  rw [mean_sum (adj H W i) (fun x X => ∑ y ∈ adj H W j, F x y X),Profile.times] at hs
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum ?_) hs
  intro x hx
  rw [mean_sum (adj H W j) (F x),Finset.mul_sum]
  exact sum_le_sum fun y hy => short_witness hr ho hw hd ht ht' hK hi hj hx hy

theorem short_diag (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2) (ht : 1/K ≤ t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    (hi : i ∈ W) :
    shortEvidence K * survive H W w t * deg H W w i ≤ 4*mean W w t (both H W i i) := by
  have hp : 0 < K := by linarith
  have hh := short_joint hr ho hw hd ht ht' hK hi hi
  have he : common H W w i i = deg H W w i :=
    sum_congr rfl fun _ hx => if_pos (adj_mem.mp hx).2
  rw [he] at hh
  have h := (Profile.safe hr.base ((show 0 ≤ 1/K by positivity).trans ht) (fun v _ => hw v)).1
  linarith only [hh,mul_nonneg (mul_pos (shortEvidence_pos hp) h).le (paths_nn hw H W i i)]

theorem short_mean (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2) (ht : 1/K ≤ t) (ht' : t ≤ 1) (hK : 1 ≤ K) :
    shortEvidence K * survive H W w t * defects H W w ≤
    4 * mean W w t (fun X => okay H X * Gap.mark H W w (blocked H W X)) := by
  simp only [Gap.mark,mul_add]
  rw [mean_add,mean_diag,mean_cross,defects,add_assoc,mul_add,mul_add 4]
  apply add_le_add
  · rw [dev,rowSum,Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (short_diag hr ho hw hd ht ht' hK hi)
      (mul_nonneg (hw i).le (abs_nonneg (1-deg H W w i)))]
  simp only [edgeSum,←sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  linarith only [mul_le_mul_of_nonneg_left
    (short_joint hr ho hw hd ht ht' hK hi (adj_sub _ _ _ hj)) (mul_pos (hw i) (hw j)).le]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
