import RepairLocal
import RepairAverage

/-!
# Summing positive neighbourhood drops without charging isolated sites
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def losses (H : Graph V) (W : Finset V) (w : V → ℝ) :=
  ∑ i ∈ W, w i * drop H w W (adj H W i)

def lossRate (L : ℝ) := 2 + 12*L*(2*L+2)

theorem losses_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    0 ≤ losses H W w :=
  sum_nonneg fun _ _ => mul_nonneg (hw _).le (drop_nn _ _ _ _)

theorem drop_row (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (hd : ∀ i ∈ W, deg H W w i ≤ L)
    (hf : Free H W) (hi : i ∈ W) :
    w i * drop H w W (adj H W i) ≤ 2*(w i * deg H W w i * |1-deg H W w i|) +
      12*L*(∑ j ∈ adj H W i, w i*w j*fault H W w i j) := by
  have hn := degree_nn hw H W i
  have h₁ := drop_le hw H (adj_sub H W i)
  change drop H w W (adj H W i) ≤ deg H W w i at h₁
  rcases le_total (deg H W w i) (1/2) with hd'|hd'
  · apply le_add_of_le_of_nonneg
    · have h : 1 ≤ 2*|1-deg H W w i| := by linarith [le_abs_self (1-deg H W w i)]
      linarith only [mul_le_mul_of_nonneg_left h₁ (hw i).le,
        mul_le_mul_of_nonneg_left h (mul_nonneg (hw i).le hn)]
    · exact mul_nonneg (by linarith) (sum_nonneg fun j _ =>
        mul_nonneg (mul_pos (hw i) (hw j)).le (fault_nn hw H W i j))
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hw i).le hn) (abs_nonneg _))
  calc
    _ ≤ 2*deg H W w i*(w i*drop H w W (adj H W i)) := by
      linarith only [mul_le_mul_of_nonneg_right hd'
        (mul_nonneg (hw i).le (drop_nn H w W (adj H W i)))]
    _ ≤ _ := by
      rw [deg,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
      refine sum_le_sum fun j hj => ?_
      have p := pivot hw hl hd hi (adj_sub H W i hj)
      linarith only [mul_le_mul_of_nonneg_left (p.drop_le hw hf) (mul_pos (hw i) (hw j)).le]

theorem losses_cost (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (hd : ∀ i ∈ W, deg H W w i ≤ L)
    (hf : Free H W) :
    losses H W w ≤ lossRate L * defects H W w := by
  have h : losses H W w ≤ 2*bias H W w W + 12*L*debt H W w W := by
    rw [bias,debt,edgeSum,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
    exact sum_le_sum fun _ hi => drop_row hw hl hd hf hi
  unfold lossRate
  linarith only [h,bias_cap hw H W,mul_le_mul_of_nonneg_left (debt_cap hw hl hd)
    (show 0 ≤ 12*L by linarith)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
