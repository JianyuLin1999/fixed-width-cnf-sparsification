import PairSix

/-!
# A strict improvement over the two rectangular blocks
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
namespace Six
open Precision Precision.Dyad Profile Real
variable {t : ℝ}

theorem left_law (t : ℝ) :
    survive cycle (left ∪ right) (fun _ => 1/2) t = testCurve 1 (1/2) t +
      exp (-(t/2))^4 * (1 - exp (-(t/2)))^3 := by
  rw [cross_law bipartition]
  simp only [right_law]
  have he (g : Finset (Fin 6) → ℝ) : mean ∅ (fun _ => 1/2) t g = g ∅ := by
    simp [mean,Profile.line]
  have h0 : (rows ∅).card = 0 := by decide
  have h1 : (rows {0}).card = 2 := by decide
  have h2 : (rows {1}).card = 2 := by decide
  have h3 : (rows {2}).card = 2 := by decide
  have h4 : (rows {0,1}).card = 3 := by decide
  have h5 : (rows {0,2}).card = 3 := by decide
  have h6 : (rows {1,2}).card = 3 := by decide
  have h7 : (rows {0,1,2}).card = 3 := by decide
  have h : exp (-t) = exp (-(t/2))^2 := by rw [sq,←exp_add];congr 1;ring
  unfold left
  rw [show ({0,1,2} : Finset (Fin 6)) = insert 0 (insert 1 (insert 2 ∅)) by rfl]
  simp only [insert_mean (by decide : (0:Fin 6) ∉ insert 1 (insert 2 (∅ : Finset (Fin 6)))),
    insert_mean (by decide : (1:Fin 6) ∉ insert 2 (∅ : Finset (Fin 6))),
    insert_mean (notMem_empty (2:Fin 6)),he]
  simp only [insert_empty_eq,h0,h1,h2,h3,h4,h5,h6,h7,
    testCurve,chance,mul_one_div,h]
  ring

theorem improves (ht : 0 < t) (strict : Bool) :
    testCurve 1 (1/2) t < sSup (values (3/2) t strict) := by
  have hb : Bip cycle (left ∪ right) := ⟨left,right,rfl,bipartition⟩
  have hl := embed hb ht (by norm_num) (by norm_num) bill strict
  rw [left_law] at hl
  have hu : 0 < 1-exp (-(t/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hl

end Six

end
end Flagship.Containers.Routing.Pair
