import RetentionLaws

/-!
# A uniform stability window at every positive number of blocks
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube

open Flagship.Projected Typical Filter
variable {Y A : Type} {β δ ε : ℝ} {t m : ℕ}


def heightBound (k : ℕ) := max (1024*((k:ℝ)+1)) (max (2*overhead k:ℝ) (8/constant k))
def slope (k : ℕ) := constant k/4

theorem slope_positive (hk : 2 ≤ k) : 0 < slope k :=
  div_pos (constant_pos (by omega)) (by norm_num)

theorem height_positive (k : ℕ) : 0 < heightBound k :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem regular_params (hk : 2 ≤ k) (ht : 1 ≤ t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : heightBound k ≤ ε*w) (hd : δ < 1)
    (hm : (m:ℝ) ≤ (1-δ)*Real.exp (slope k*ε*t*w)) :
    5 ≤ w ∧ 512*((k:ℝ)+1) ≤ ε/2*w ∧ (overhead k:ℝ) ≤ ε/2*fieldSize (dim k w) ∧
      ready k t w (ε/2) m δ := by
  obtain ⟨h₁,h₂,h₃⟩ := (show 1024*((k:ℝ)+1) ≤ ε*w ∧ (2*overhead k:ℝ) ≤ ε*w ∧
      8/constant k ≤ ε*w by simpa only [heightBound,max_le_iff] using hs)
  have hw : 5 ≤ w := by
    have he : (5:ℝ) ≤ w := by
      linarith only [h₁,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) w) hε',Nat.cast_nonneg (α:=ℝ) k]
    exact_mod_cast he
  refine ⟨hw,by linarith only [h₁],?_,?_⟩
  · have he : (w:ℝ) ≤ fieldSize (dim k w) := by
      exact_mod_cast Nat.le_of_succ_le (board_shape hk hw).big.2.2.1
    linarith only [mul_le_mul_of_nonneg_left he hε.le,h₂]
  let y := slope k*ε*t*w
  have hc := constant_pos (by omega : 0 < k)
  have hy : 2 ≤ y := by
    have hu := (div_le_iff₀ hc).mp h₃
    have hx : (1:ℝ) ≤ t := by exact_mod_cast ht
    unfold y slope
    linarith only [hu,mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ constant k*ε*w)]
  have h₄ : 4 < Real.exp y := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr hy)
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_two]
  have he : constant k*(ε/2)*t*w = y + y := by unfold y slope;ring
  rw [ready,he,Real.exp_add,← mul_assoc]
  have hp := mul_pos (sub_pos.mpr hd) (Real.exp_pos y)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [mul_comm 4]
  exact mul_lt_mul_of_pos_left h₄ hp

end
end Robust.Explicit
