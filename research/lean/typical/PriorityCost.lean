import PriorityCount

/-!
# Only live anchors are paid for, the other tables have lower order
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}


theorem local_whp (m : ℕ) (hy : 0 < y) (hz : 0 < z) (he : 0 < ε) :
    WHP 2 fun n H => norm m n (localChosen m (cutoff 2 z n) (maskSize y n) H).card ≤
      cost m y z + ε := by
  let A := fun n => localList n m (cutoff 2 z n) (maskSize y n)
  have hp := density_pos (m+1)
  have he' : 0 < ε/2 := by positivity
  apply (prescribed m A (fun _ => local_sets _ _ _ _) he').mono
  filter_upwards [priority_bound m hy hz (div_pos he' hp),
    (scale_top (le_refl 2)).eventually_gt_atTop 0] with n hh hr H hH
  have hu : norm m n (A n).card ≤ unitCost m y z + ε/2/density (m+1) := by
    apply le_trans _ hh
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (within_bound _ _ _ _)) (by positivity))
      (by positivity)
  apply hH.trans
  have hf := mul_le_mul_of_nonneg_left hu hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hf
  unfold cost
  linarith

theorem cheaper (m : ℕ) (ha : 0 < a) (ha' : a < Real.log 2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, norm m n (n.choose m * copies a n) ≤ ε := by
  filter_upwards [margin (le_refl 2) (sub_pos.mpr ha') (2/ε) m,
    (scale_top (le_refl 2)).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with n h hr hn
  have hs := mul_le_mul_of_nonneg_right h (Real.exp_pos (a*scale 2 n)).le
  rw [← Real.exp_add,show (Real.log 2-a)*scale 2 n+a*scale 2 n =
    Real.log 2*scale 2 n by ring,Packing.graph_log hn,Real.exp_log (by positivity)] at hs
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ he] at hs
  rw [norm,div_le_iff₀ (by positivity),Nat.cast_mul,pow_succ]
  have hl : (n.choose m:ℝ) ≤ (n:ℝ)^m := by exact_mod_cast Nat.choose_le_pow _ _
  have hv := mul_le_mul hl (copies_le hr.le ha) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right hv (pow_pos hr _).le).trans
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (n:ℝ)^m by positivity)]

theorem group_le (hz : 0 < z) (m : ℕ) (hg : z*m ≤ γ) :
    ∀ᶠ n in atTop, 0 < cutoff 2 z n ∧ cutoff 2 z n*m ≤ cutoff 2 γ n := by
  filter_upwards [((scale_top (le_refl 2)).const_mul_atTop hz).eventually_ge_atTop 1,
      (scale_top (le_refl 2)).eventually_gt_atTop 0] with n ht hr
  refine ⟨Nat.le_floor (by simpa using ht),Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ z*scale 2 n))
    (Nat.cast_nonneg (α:=ℝ) m)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hg hr.le

end
end Typical.Buckets
