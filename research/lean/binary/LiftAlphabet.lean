import LiftRetention
import LargeAlphabet

/-!
# Sparse letters meeting sets of vanishing relative size
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

/-- Set N = l⁴. Avoidance is now required down to density l⁻³. -/
theorem tiny_hits (hk : 0 < K) :
    ∀ᶠ l : ℕ in atTop, ∃ Y : Alphabet ((l^4)^(K+2)) (((l^4)^K)^2),
      Regular Y (l^4) ((l^4)^K) (1/(l:ℝ)^3) := by
  have ha := (slow (4*K*2) (by norm_num : (0:ℝ) < 1)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have ht : Tendsto (fun l : ℕ => l^4) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ha,ht.eventually (failure_small hk),eventually_ge_atTop 4]
    with l ha hf hl
  have hp : (4:ℝ) ≤ l := by exact_mod_cast hl
  have h₀ : (0:ℝ) < l := by linarith
  have hn : (4:ℝ) ≤ (l:ℝ)^4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hp 4]
  have h₁ : 1 ≤ ((l:ℝ)^4)^(K+2) := one_le_pow₀ (by linarith)
  rw [pow_mul,pow_mul] at ha
  refine sparse_design (by positivity) ?_ ?_ ?_ hf <;> push_cast
  · rw [pow_add]
    field_simp
    linarith
  · rw [pow_add]
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) hp 12]
  · rw [show -(1/(l:ℝ)^3)*(l:ℝ)^4 = -1*l by field_simp]
    linarith only [ha,h₁]

/-- Fixing l² bits must be rarer than a hot zero. -/
theorem pattern_bound (K : ℕ) :
    ∀ᶠ l : ℕ in atTop, 2*(((l^4)^(K+2):ℕ):ℝ) ≤ Real.exp (1/(l:ℝ))^(l^2) := by
  have ha := (slow (4*(K+2)) (by norm_num : (0:ℝ) < 1)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [ha,eventually_gt_atTop 0] with l ha hl
  rw [pow_mul,neg_one_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (by positivity)] at ha
  rw [← Real.exp_nat_mul]
  push_cast
  rw [show (l:ℝ)^2*(1/l) = l by field_simp]
  linarith only [ha]

end
end Flagship.Binary.Lift
