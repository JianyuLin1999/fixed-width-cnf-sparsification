import EdgeDensity
import EdgePartition

/-!
# Available weight in any prescribed set of sites
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

/-- Weight of the legal one-point extensions in S, counting repeated sites. -/
def room (H : Graph V) (S : Finset V) (w : V → ℝ) := advance S w (okay H)

def after (H : Graph V) (S : Finset V) (w : V → ℝ) (F : ℝ → ℝ) :=
  advance S w (fun X => okay H X * F (room H S w X))

omit [DecidableEq V] in
theorem ok_nn (H : Graph V) (X : Finset V) : 0 ≤ okay H X := by
  unfold okay
  split <;> norm_num

theorem room_nn (hw : ∀ v, 0 < w v) (H : Graph V) (S X : Finset V) :
    0 ≤ room H S w X :=
  sum_nonneg fun j _ => mul_nonneg (hw j).le (ok_nn _ _)

theorem room_down (hw : ∀ v, 0 < w v) (H : Graph V) (S X : Finset V) (v : V) :
    room H S w (insert v X) ≤ room H S w X := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j).le
  rw [insert_comm j v]
  exact force_le H v (insert j X)

theorem room_none (h : ¬Legal H X) (S : Finset V) (w : V → ℝ) :
    room H S w X = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have hn : ¬Legal H (insert j X) := fun he => h (he.mono (subset_insert j X))
  simp [okay,hn]

theorem after_cdf (hw : ∀ v, 0 < w v) (ht : 0 < t) (hs : s ∈ Set.Icc 0 t)
    (H : Graph V) (S X : Finset V) :
    after H S w (cdf t s) X ≤ room H S w X * cdf t s (room H S w X) := by
  rw [show room H S w X * cdf t s (room H S w X) =
    ∑ j ∈ S, w j * (okay H (insert j X) * cdf t s (room H S w X)) by
      simp only [room,advance,Finset.sum_mul,mul_assoc]]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (ok_nn _ _)) (hw j).le
  exact cdf_mono ht hs.1 hs.2 (room_nn hw _ _ _) (room_down hw H S X j)

theorem after_zero (H : Graph V) (S X : Finset V) (w : V → ℝ) (t : ℝ) :
    after H S w (cdf t 0) X = 0 := by simp [after,advance,cdf_zero]

theorem after_full (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (H : Graph V) (S X : Finset V) :
    after H S w (cdf t t) X = room H S w X := by
  refine sum_congr rfl fun j _ => ?_
  simp only [cdf_full ht (room_nn hw H S (insert j X)),mul_one]

theorem after_d (hw : ∀ v, 0 < w v) (ht : 0 < t) (H : Graph V) (S X : Finset V)
    (s : ℝ) : HasDerivAt (fun r => after H S w (cdf t r) X)
      (after H S w (density t s) X) s :=
  HasDerivAt.fun_sum (u:=S)
    (A:=fun j r => w j * (okay H (insert j X) * cdf t r (room H S w (insert j X))))
    (A':=fun j => w j * (okay H (insert j X) * density t s (room H S w (insert j X))))
    fun _ _ => ((cdf_d ht (room_nn hw _ _ _) s).const_mul _).const_mul _

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
