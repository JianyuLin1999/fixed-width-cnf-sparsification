import RobustOptimum

/-!
# The loss can increase by at most the intensity increment times the support size
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Window
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {a b t β p q δ κ : ℝ} {r : ℕ}
variable {m : ℕ}

theorem slope (hb : Based H W) (ha : 0 ≤ a) (hab : a ≤ b) :
    loss (odds b) H W ≤ loss (odds a) H W + (b-a)*W.card := by
  have hv : Legal H ∅ := fun E he hs => (hb E he).1.ne_empty (subset_empty.mp hs)
  have hpos : 0 < downMass (odds a) (Legal H) W := by
    simpa [sectionMass] using zero_lt_one.trans_le (at_least_one (odds_nonneg ha) hv W)
  have hle : downMass (odds a) (Legal H) W ≤ downMass (odds b) (Legal H) W := by
    refine sum_le_sum fun Y _ => ?_
    unfold downWeight
    split
    · exact pow_le_pow_left₀ (odds_nonneg ha)
        (sub_le_sub (Real.exp_le_exp.mpr hab) le_rfl) _
    · exact le_rfl
  simp only [loss,odds_one,Real.log_exp]
  linarith only [Real.log_le_log hpos hle]

theorem endpoint (hb : Based H W) (ha : 0 ≤ a)
    (h : ∀ b, a < b → p ≤ loss (odds b) H W) :
    p ≤ loss (odds a) H W := by
  apply le_of_forall_pos_le_add
  intro e he
  let d := e / (W.card + 1:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have heq : d * (W.card + 1:ℝ) = e := div_mul_cancel₀ _ (by positivity)
  have hu : a < a+d := by linarith
  exact (h _ hu).trans ((slope hb ha hu.le).trans (by linarith))

end Window
end
end Flagship.Containers.Routing
