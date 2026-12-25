import BendTrace
import BendClip

/-!
# The normalized walk count is close to an integer
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def root (H : Graph V) (W : Finset V) (w : V → ℝ) (i : V) :=
  √(clip H W w i)*scale H W w i

theorem row_bound (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i : W) :
    (∑ j : W, adjacency H W (clip H W w) i j * root H W w j) ≤ root H W w i := by
  rw [row]
  have ha : (∑ j ∈ adj H W i, √(clip H W w i)*√(clip H W w j)*root H W w j) =
      √(clip H W w i)*deg H W w i := by
    rw [deg,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [root,mul_assoc,←mul_assoc (√(clip H W w j)),←sq,sq_sqrt (clip_pos hw H W j).le,clip_mul]
  rw [ha]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sqrt_nonneg _)

theorem count (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i) :
    ∃ n : ℕ,
    let a := clip H W w
    |2*Fragments.price a H + edgeSum H W a (common H W a) - 2*n| ≤
      16*(2*Fragments.price a H - edgeSum H W a (closed H W a)) := by
  have hp := clip_pos hw H W
  have hh (i : W) : 0 < root H W w i :=
    mul_pos (sqrt_pos.mpr (hp i)) (scale_pos _ _ _ _)
  have hn (i j : W) : 0 ≤ adjacency H W (clip H W w) i j := by
    simp only [adjacency,Matrix.of_apply]
    split <;> positivity
  have he := rounded (symmetric H W (clip H W w)) hh hn (row_bound hw H W)
  rw [second hp hr ho,third hp,fourth hp] at he
  exact he

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
