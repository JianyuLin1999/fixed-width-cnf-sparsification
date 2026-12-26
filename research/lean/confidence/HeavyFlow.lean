import HeavyScan
import DyadMean

/-!
# Varying the sampling time of the second block
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}

variable {A B C : Finset V} {s : ℝ}

def slope (H : Graph V) (A B : Finset V) (w : V → ℝ) (t s : ℝ) :=
  ∑ v ∈ B, w v * (trial H A B w t s {v} - trial H A B w t s ∅)

theorem trial_deriv (H : Graph V) (A B : Finset V) (w : V → ℝ) (t s : ℝ) :
    HasDerivAt (fun x => trial H A B w t x ∅) (slope H A B w t s) s := by
  let f (Y : Finset V) := mean A w t (fun X => okay H (Y ∪ (X ∪ ∅)))
  refine (Profile.rate B w s f).congr_deriv ?_
  unfold Profile.gen slope
  rw [Dyad.mean_sum B (fun v X => w v * (f (insert v X) - f X))]
  refine sum_congr rfl fun v _ => ?_
  rw [Profile.times,Dyad.mean_sub (fun X => f (insert v X)) f]
  simp only [f,trial,union_empty,insert_union,union_singleton,union_insert]

theorem trial_le_one (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (H : Graph V) (A B S : Finset V) : trial H A B w t s S ≤ 1 := by
  unfold trial
  apply le_trans _ (fixed B w s 1).le
  apply Profile.monotone hs (fun v _ => (hw v).le)
  intro Y _
  apply le_trans _ (fixed A w t 1).le
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  unfold okay
  split <;> norm_num

theorem trial_le (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (H : Graph V) (A B S : Finset V) :
    trial H A B w t s S ≤ trial H A B w t s ∅ := by
  unfold trial
  apply Profile.monotone hs (fun v _ => (hw v).le)
  intro Y _
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  rw [union_empty]
  by_cases h : Legal H (Y ∪ (X ∪ S))
  · have he : Legal H (Y ∪ X) :=
      fun E he hE => h E he (hE.trans (union_subset_union Subset.rfl subset_union_left))
    simp [okay,h,he]
  simp only [okay,if_neg h]
  split <;> norm_num

/-- Any subfamily of the coordinates gives a differential inequality.
This permits unused vertices of the second block. -/
theorem slope_le (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hC : C ⊆ B) (h : ∀ v ∈ C, trial H A B w t s {v} ≤ a) :
    slope H A B w t s ≤ (∑ v ∈ C, w v) * (a - trial H A B w t s ∅) := by
  unfold slope
  rw [←sum_sdiff hC,sum_mul]
  apply add_le_of_nonpos_of_le
  · exact sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hw v).le
      (sub_nonpos.mpr (trial_le hw ht hs H A B {v}))
  exact sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (h v hv) _) (hw v).le

end
end Flagship.Containers.Routing.Precision.Heavy
