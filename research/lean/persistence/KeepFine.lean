import KeepLocalExact

/-!
# The sharper pair estimate uses just the admissible single replacements
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def fine (H : Graph V) (W : Finset V) (z q w : V → ℝ) :=
  sumOn H W z w fun Y u => pairAt H W Y q u

theorem fine_bound (H : Graph V) (W : Finset V) (hz : ∀ v, 0 ≤ z v) (hq : ∀ v, 0 ≤ q v)
    (hw : ∀ v, 0 ≤ w v) : fanSum H W z q w ≤ fine H W z q w := by
  rw [by_pivot]
  refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (at_le H W Y hq v) (hw v)) ?_) (Rounding.product_nn hz Y)
  unfold okay
  split <;> norm_num

def allExtendible (H : Graph V) (W : Finset V) :=
  ∀ Y ⊆ W, Legal H Y → ∀ u ∈ Y, extendible H W Y u

theorem fine_eq (he : allExtendible H W) (z q w : V → ℝ) :
    fanSum H W z q w = fine H W z q w := by
  rw [by_pivot]
  refine sum_congr rfl fun Y hy => congrArg (product z Y * ·) ?_
  by_cases h : Legal H Y
  · exact congrArg (okay H Y * ·) (sum_congr rfl fun u hu => congrArg (w u * ·)
      (extensions (he Y (mem_powerset.mp hy) h u hu) q))
  simp [okay,h]

theorem fine_iff (hz : ∀ v, 0 < z v) (hq : ∀ v, 0 < q v) (hw : ∀ v, 0 < w v) :
    fanSum H W z q w = fine H W z q w ↔ allExtendible H W := by
  refine ⟨?_,fun h => fine_eq h z q w⟩
  intro he Y hs hy u hu
  by_contra hn
  apply he.not_lt
  rw [by_pivot]
  have hh (X : Finset V) (v : V) (_ : v ∈ X) :
      w v * sumAt H W X q v ≤ w v * pairAt H W X q v :=
    mul_le_mul_of_nonneg_left (at_le _ _ _ (fun i => (hq i).le) _) (hw v).le
  refine sum_lt_sum (fun X _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_sum (hh X)) ?_)
      (Rounding.product_nn (fun v => (hz v).le) X)) ⟨Y,mem_powerset.mpr hs,?_⟩
  · unfold okay
    split <;> norm_num
  simp only [okay,hy,↓reduceIte,one_mul]
  exact mul_lt_mul_of_pos_left (sum_lt_sum (hh Y)
    ⟨u,hu,mul_lt_mul_of_pos_left (lt_of_le_of_ne (at_le _ _ _ (fun i => (hq i).le) _)
      (mt (local_iff hq).mp hn)) (hw u)⟩) (prod_pos fun v _ => hz v)

end
end Flagship.Containers.Routing.Persistence
