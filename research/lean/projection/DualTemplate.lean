import ArrayScale

/-!
# The legal template law for a block

The rows encode r independent dual systems. Each test can couple all
r coordinates of one slot. The final estimate is exponential in the
number of slots at every fixed positive mean deficiency.
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {d r q : ℕ}

def template (r d q : ℕ) := tuples compatible q (diagonal r d)
def slack (q : ℕ) : ℝ := 4*(1/(2:ℝ)^q)

theorem mem_template {z : Fin q → Address r d} :
    z ∈ template r d q ↔ Legal compatible z ∧ ∀ i, z i ∈ diagonal r d := by
  simp [template,tuples]

theorem mem_diagonal {z : Address r d} :
    z ∈ diagonal r d ↔ ∀ i, (z i).1 ⬝ᵥ (z i).2 = 1 := by
  simp [diagonal,Flagship.Dual.diag]

theorem dim_pos (hd : 18*rank r q ≤ d) : 1 ≤ d := by
  have h : 0 < rank r q := Nat.mul_pos (by omega) (by omega)
  omega

theorem small_error (hq : 0 < q) : 1/(2:ℝ)^q ≤ 1/2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ q from hq)

theorem template_nonempty (hd : 18*rank r q ≤ d) (hq : 0 < q) :
    (template r d q).Nonempty := by
  refine (mix_array hd).exists_tuple compatible_symm (one_le_pow₀ (by norm_num))
    (tolerance_pos _ _ _) ((margin_small (dim_pos hd) _ _).trans_lt ?_)
  exact mul_lt_of_lt_one_left (diagonal_pos (dim_pos hd) r) ((small_error hq).trans_lt (by norm_num))

theorem template_bound (hd : 18*rank r q ≤ d) (hq : 0 < q)
    {f : Address r d → ℝ} (hf : UnitWeight f) {a : ℝ} (ha : 0 ≤ a)
    (h : ∑ x ∈ diagonal r d, f x ≤ (1-a)*(diagonal r d).card) :
    (∑ z ∈ template r d q, ∏ i, f (z i)) ≤
      Real.exp ((q:ℝ)*(slack q - a)) * (template r d q).card :=
  (mix_array hd).moment compatible_symm (one_le_pow₀ (by norm_num))
    (tolerance_pos _ _ _) (small_error hq) (margin_small (dim_pos hd) q r) hf ha h

end
end Robust.Mixing
