import BendClip
import BendEdgeSum

/-!
# How much total weight is lost by normalizing the matrix
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def drop (H : Graph V) (W : Finset V) (w : V → ℝ) (i : V) :=
  deg H W w i - deg H W (clip H W w) i

theorem drop_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i : V) :
    0 ≤ drop H W w i :=
  sub_nonneg.mpr (sum_le_sum fun j _ => clip_le hw H W j)

theorem budget (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    crossCost H W W w w - crossCost H W W (clip H W w) w ≤ dev H W w := by
  rw [crossCost,crossCost,←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_right (reduction hw H W i) (degree_nn hw H W i)]

theorem damage (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    ∑ i ∈ W, w i * drop H W w i ≤ dev H W w := by
  have h := budget hw H W
  rw [cross_symm H W W (clip H W w) w] at h
  simpa only [drop,mul_sub,sum_sub_distrib,crossCost] using h

theorem cost_loss (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i) :
    Fragments.price w H - Fragments.price (clip H W w) H ≤ dev H W w := by
  have ha := budget hw H W
  have he : crossCost H W W (clip H W w) w -
      crossCost H W W (clip H W w) (clip H W w) ≤ dev H W w := by
    unfold crossCost
    rw [←sum_sub_distrib]
    exact le_trans (sum_le_sum fun i _ => by
      rw [←mul_sub]; exact mul_le_mul_of_nonneg_right (clip_le hw H W i) (drop_nn hw H W i))
      (damage hw H W)
  rw [cross_total hr ho] at ha
  rw [cross_total hr ho (clip H W w)] at he
  linarith only [ha,he]

def deviation (H : Graph V) (W : Finset V) (w : V → ℝ) (i : V) :=
  |1-deg H W w i| + drop H W w i

theorem lost_rows (hw : ∀ i, 0 < w i) (hK : 0 ≤ K) (hd : ∀ i ∈ W, deg H W w i ≤ K) :
    rowSum H W w (deviation H W w) ≤ (1+K)*dev H W w := by
  have h : rowSum H W w (drop H W w) ≤ K*dev H W w := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (damage hw H W) hK)
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_right (hd i hi) (mul_nonneg (hw i).le (drop_nn hw H W i))]
  simp only [rowSum,deviation,mul_add,sum_add_distrib]
  unfold dev rowSum at h ⊢
  linarith only [h]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
