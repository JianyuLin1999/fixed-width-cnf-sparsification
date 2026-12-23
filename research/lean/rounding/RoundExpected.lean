import RoundSeries
import RoundHeat

/-!
# Expected price of the three parts of the cover
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def fractional (A : Graph V) (b : Finset V → ℝ) (q : V → ℝ) :=
  ∑ S ∈ A, b S * product q S

theorem singletons (hk : 0 < k) (hq : ∀ v, 0 ≤ q v)
    (hb : ∀ S ∈ A, 0 ≤ b S) (hw : ∀ S ∈ A, S ⊆ W) :
    mean W (draw q k) (singletonBill A b q) ≤ 4 * fractional A b q := by
  unfold singletonBill fractional
  rw [linear,mul_sum]
  apply sum_le_sum
  intro S hs
  rw [times,present (hw S hs),mul_assoc (4*b S),mul_comm _ (product _ _),←mul_assoc 4 (b S) (product q S)]
  exact mul_le_mul_of_nonneg_left (pins_one hk hq S) (by have := hb S hs; positivity)

theorem samples (hk : 0 < k) (hq : ∀ v, 0 ≤ q v)
    (hb : ∀ S ∈ A, 0 ≤ b S) (hw : ∀ S ∈ A, S ⊆ W) (hs : ∀ S ∈ A, S.card ≤ k) :
    mean W (draw q k) (tickets A b q k) ≤ 3 * time k * fractional A b q := by
  unfold tickets fractional
  rw [linear,mul_sum]
  apply sum_le_sum
  intro S h
  rw [times]
  refine (mul_le_mul_of_nonneg_left (proj_mean hk hq (hw S h) (hs S h))
    (mul_nonneg (time_nn hk) (hb S h))).trans_eq ?_
  ring

theorem remainder [Fintype V] (hk : 0 < k) (hq : ∀ v, 0 ≤ q v)
    (hb : ∀ S ∈ A, 0 ≤ b S) (hw : ∀ S ∈ A, S ⊆ W) (hs : ∀ S ∈ A, S.card ≤ k) :
    mean W (draw q k) (toll A b q k W) ≤ fractional A b q := by
  rw [rewritten hk hq]
  refine (compare (draw_valid hk hq) fun X _ => charged hk hb hs W X).trans ?_
  simp only [within,sum_filter]
  rw [linear]
  apply sum_le_sum
  intro S h
  have he (Y : Finset V) : (if S ⊆ Y then b S else 0) =
      b S * if S ⊆ Y then 1 else 0 := by simp [mul_ite]
  simp_rw [he,times,present (hw S h)]
  exact mul_le_mul_of_nonneg_left (product_bound hk hq S) (hb S h)

end
end Flagship.Containers.Routing.Rounding
