import BendPaths

/-!
# An edge packing with a symmetric normalization
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def scale (H : Graph V) (W : Finset V) (w : V → ℝ) (i : V) := max 1 (deg H W w i)

def clip (H : Graph V) (W : Finset V) (w : V → ℝ) (i : V) := w i / scale H W w i

theorem scale_ge (H : Graph V) (W : Finset V) (w : V → ℝ) (i : V) :
    1 ≤ scale H W w i := le_max_left _ _

theorem scale_pos (H : Graph V) (W : Finset V) (w : V → ℝ) (i : V) :
    0 < scale H W w i := one_pos.trans_le (scale_ge _ _ _ _)

theorem clip_pos (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i : V) :
    0 < clip H W w i := div_pos (hw i) (scale_pos _ _ _ _)

theorem clip_mul (H : Graph V) (W : Finset V) (w : V → ℝ) (i : V) :
    clip H W w i * scale H W w i = w i := div_mul_cancel₀ _ (scale_pos _ _ _ _).ne'

theorem clip_le (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i : V) :
    clip H W w i ≤ w i := div_le_self (hw i).le (scale_ge _ _ _ _)

theorem reduction (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i : V) :
    w i - clip H W w i ≤ w i * |1-deg H W w i| := by
  have h : scale H W w i - 1 ≤ |1-deg H W w i| := by
    rw [scale,sub_le_iff_le_add,max_le_iff]
    constructor <;> linarith [abs_nonneg (1-deg H W w i),neg_le_abs (1-deg H W w i)]
  have he := mul_le_mul (clip_le hw H W i) h (sub_nonneg.mpr (scale_ge _ _ _ _)) (hw i).le
  linarith only [he,clip_mul H W w i]

theorem row_budget (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i : V) :
    clip H W w i * deg H W (clip H W w) i ≤ w i := by
  have h : deg H W (clip H W w) i ≤ deg H W w i := sum_le_sum fun j _ => clip_le hw H W j
  exact (mul_le_mul_of_nonneg_left (h.trans (le_max_right 1 _))
    (clip_pos hw H W i).le).trans_eq (clip_mul H W w i)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
