import EdgeMotion
import EdgeRoom

/-!
# Comparison between occupied and empty neighbourhoods, without a rank restriction
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def testValue (H : Graph V) (S : Finset V) (w : V → ℝ) (t s : ℝ) (X : Finset V) :=
  (if Disjoint S X then 0 else okay H X * (room H S w X + rate t (room H S w X))) -
    after H S w (cdf t s) X

theorem test_step (hw : ∀ v, 0 < w v) (ht : 0 < t) (hs : s ∈ Set.Icc 0 t)
    (H : Graph V) (S : Finset V) (X : Finset V) (hn : ¬Disjoint S X) :
    okay H X * density t s (room H S w X) ≤ testValue H S w t s X := by
  rw [testValue,if_neg hn]
  have ha := after_cdf hw ht hs H S X
  by_cases hx : Legal H X
  · simp only [okay,if_pos hx,one_mul]
    linarith only [ha,balance ht (room_nn hw H S X) s]
  rw [room_none hx S w,zero_mul] at ha
  simp only [okay,if_neg hx,zero_mul]
  linarith only [ha]

theorem test_advance (hw : ∀ v, 0 < w v) (ht : 0 < t) (hs : s ∈ Set.Icc 0 t)
    (H : Graph V) (S X : Finset V) :
    0 ≤ advance S w (testValue H S w t s) X + -after H S w (density t s) X := by
  rw [←sub_eq_add_neg]
  refine sub_nonneg.mpr (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j).le)
  exact test_step hw ht hs H S (insert j X) (not_disjoint_iff.mpr ⟨j,hj,mem_insert_self _ _⟩)

theorem test_value_nn (hw : ∀ v, 0 < w v) (ht : 0 < t) (hs : S ⊆ W) (H : Graph V) :
    0 ≤ mean W w t (testValue H S w t t) := by
  refine increasing_test hw ht (F:=testValue H S w t)
    (G:=fun s X => -after H S w (density t s) X) hs ?_ ?_ ?_
  · intro X hx
    rw [testValue,if_pos hx,after_zero,sub_zero]
  · intro s _ X
    exact (after_d hw ht H S X s).const_sub _
  exact fun _ hs' => test_advance hw ht hs' H S

/-- For an arbitrary forbidden family, the available weight in S on samples
missing S is paid for by a decreasing function of the available weight on samples
meeting S. The unnormalised expectations include only legal samples. -/
theorem occupied (hw : ∀ v, 0 < w v) (ht : 0 < t) (hs : S ⊆ W) (H : Graph V) :
    mean W w t (fun X => if Disjoint S X then room H S w X else 0) ≤
      mean W w t (fun X => if Disjoint S X then 0 else okay H X * rate t (room H S w X)) := by
  apply sub_nonneg.mp
  rw [←mean_sub]
  refine (test_value_nn hw ht hs H).trans_eq (mean_congr ?_)
  intro X _
  rw [testValue,after_full hw ht]
  by_cases hn : Disjoint S X
  · simp [hn]
  by_cases hx : Legal H X
  · simp [hn,okay,hx]
  simp [hn,okay,hx,room_none hx]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
