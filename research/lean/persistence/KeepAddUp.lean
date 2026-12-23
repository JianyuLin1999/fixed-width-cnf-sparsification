import KeepPivotLaw

/-!
# Adding inequalities at all possible exchanges
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

variable {g h' : Finset V → V → ℝ}

def eachPivot (H : Graph V) (W : Finset V) (P : Finset V → V → Prop) :=
  ∀ Y ⊆ W, Legal H Y → ∀ u ∈ Y, P Y u

theorem add_up (hz : ∀ v, 0 ≤ z v) (hw : ∀ v, 0 ≤ w v)
    (hh : eachPivot H W (fun Y u => g Y u ≤ h' Y u)) :
    sumOn H W z w g ≤ sumOn H W z w h' := by
  refine sum_le_sum fun Y hy => mul_le_mul_of_nonneg_left ?_ (Rounding.product_nn hz Y)
  by_cases h : Legal H Y
  · simp only [okay,h,↓reduceIte,one_mul]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
      (hh Y (mem_powerset.mp hy) h u hu) (hw u)
  simp [okay,h]

theorem add_up_eq (hz : ∀ v, 0 < z v) (hw : ∀ v, 0 < w v)
    (hh : eachPivot H W (fun Y u => g Y u ≤ h' Y u))
    (he : sumOn H W z w g = sumOn H W z w h') :
    eachPivot H W (fun Y u => g Y u = h' Y u) := by
  intro Y hs hy u hu
  by_contra hn
  apply he.not_lt
  have hp (X : Finset V) (hs' : X ⊆ W) (hx : Legal H X) (v : V) (hv : v ∈ X) :=
    mul_le_mul_of_nonneg_left (hh X hs' hx v hv) (hw v).le
  refine sum_lt_sum (fun X hx => ?_) ⟨Y,mem_powerset.mpr hs,?_⟩
  · by_cases h : Legal H X
    · simp only [okay,h,↓reduceIte,one_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum (hp X (mem_powerset.mp hx) h))
        (Rounding.product_nn (fun v => (hz v).le) X)
    simp [okay,h]
  simp only [okay,hy,↓reduceIte,one_mul]
  exact mul_lt_mul_of_pos_left (sum_lt_sum (hp Y hs hy)
    ⟨u,hu,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hh Y hs hy u hu) hn) (hw u)⟩)
      (prod_pos fun v _ => hz v)

theorem sum_scale (H : Graph V) (W : Finset V) (z w : V → ℝ)
    (g : Finset V → V → ℝ) (a : ℝ) :
    sumOn H W z w (fun Y u => a * g Y u) = a * sumOn H W z w g := by
  simp only [sumOn,volume,mul_sum]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun u _ => ?_
  ring

theorem some_pivot (hz : ∀ v, 0 ≤ z v) (hw : ∀ v, 0 ≤ w v) (hp : 0 < sumOn H W z w g) :
    ∃ Y ⊆ W, Legal H Y ∧ ∃ u ∈ Y, 0 < g Y u := by
  by_contra! hn
  exact hp.not_ge ((add_up (h':=fun _ _ => 0) hz hw (H:=H) (W:=W) hn).trans
    (by simp [sumOn,volume]))

end
end Flagship.Containers.Routing.Persistence
