import BendSpectral

/-!
# A positive vector controlling the spectrum
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

open Matrix WithLp
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem max_ratio {h f : ι → ℝ} (hh : ∀ i, 0 < h i) (hf : f ≠ 0) :
    ∃ i, 0 < |f i| ∧ ∀ j, |f j| ≤ h j * (|f i|/h i) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |f i|/h i) ⟨j,mem_univ _⟩
  have he : 0 < |f i|/h i := (div_pos (abs_pos.mpr hj) (hh j)).trans_le (hi j (mem_univ _))
  exact ⟨i,(div_pos_iff_of_pos_right (hh i)).mp he,fun k => (div_le_iff₀' (hh k)).mp (hi k (mem_univ _))⟩

omit [DecidableEq ι] in
theorem max_bound {h f : ι → ℝ} (hh : ∀ i, 0 < h i) (hn : ∀ i j, 0 ≤ A i j)
    (hu : ∀ i, ∑ j, A i j * h j ≤ h i) (hf : f ≠ 0)
    (hv : A *ᵥ f = x • f) : |x| ≤ 1 := by
  obtain ⟨i,hi,hj⟩ := max_ratio hh hf
  apply le_of_mul_le_mul_right _ hi
  rw [one_mul,←abs_mul,←smul_eq_mul,←Pi.smul_apply,←hv,mulVec,dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, A i j * (h j * (|f i|/h i)) := by
      exact sum_le_sum fun j _ => by
        rw [abs_mul,abs_of_nonneg (hn i j)]
        exact mul_le_mul_of_nonneg_left (hj j) (hn i j)
    _ = (∑ j, A i j * h j) * (|f i|/h i) := by simp only [Finset.sum_mul,mul_assoc]
    _ ≤ h i * (|f i|/h i) := mul_le_mul_of_nonneg_right (hu i) (div_pos hi (hh i)).le
    _ = _ := mul_div_cancel₀ _ (hh i).ne'

theorem rounded {h : ι → ℝ} (ha : A.IsHermitian)
    (hh : ∀ i, 0 < h i) (hn : ∀ i j, 0 ≤ A i j)
    (hu : ∀ i, ∑ j, A i j * h j ≤ h i) :
    ∃ n : ℕ, |(A^2).trace + (A^3).trace - 2*n| ≤ 16*((A^2).trace - (A^4).trace) := by
  apply trace_integer ha
  intro i
  exact max_bound hh hn hu ((ofLp_eq_zero 2).ne.2 (ha.eigenvectorBasis.orthonormal.ne_zero i))
    (ha.mulVec_eigenvectorBasis i)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
