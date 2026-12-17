import OneDensity

/-!
# Finite thresholds for the two-round bound
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

def scale (n : ℕ) := 4 + 2*(n.log2+1)

theorem scale_pairs (n : ℕ) : (pairs n).card ≤ 2^scale n := by
  refine (pair_count n).trans ((Nat.pow_le_pow_left (Nat.lt_log2_self (n := n)).le 2).trans ?_)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold scale;omega)

theorem scale_le (hn : 0 < n) : (scale n:ℝ) ≤ 6 + 4*Real.log n := by
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^n.log2)
    (show (2:ℝ)^n.log2 ≤ n by exact_mod_cast Nat.log2_self_le hn.ne')
  rw [Real.log_pow] at h
  unfold scale
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) n.log2)]

theorem scale_q (hω : 0 < ω) (hs : 32*j ≤ ω^2) (hp : 0 ≤ p) :
    4096*(j:ℝ)^2*(p/ω^6) ≤ p := by
  have h := pow_le_pow_left₀ (by positivity) hs 3
  rw [←pow_mul,show 2*3 = (6:ℕ) by decide] at h
  have h₁ : 4096*(j:ℝ)^2 ≤ ω^6 := by
    by_cases hj : j = 0
    · simp [hj]; positivity
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right hj' (sq_nonneg (j:ℝ)),sq_nonneg (j:ℝ)]
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right h₁ hp).trans_eq (by ring)

theorem scale_exponent (hΔ : 1 ≤ Δ) (hj : 4 ≤ j)
    (hd : (Δ:ℝ) ≤ ω) (hs : 32*j ≤ ω^2) :
    2*(j:ℝ)*Δ + 1 ≤ ω^5/4 := by
  have h₁ : 1 ≤ (Δ:ℝ) := by exact_mod_cast hΔ
  have h₂ : 4 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₃ : (1:ℝ) ≤ ω := h₁.trans hd
  have h₄ : (Δ:ℝ) ≤ ω^3 := hd.trans
    ((pow_one ω).symm.le.trans (pow_le_pow_right₀ h₃ (by decide)))
  have h₅ := mul_le_mul hs h₄ (Nat.cast_nonneg _) (sq_nonneg _)
  nlinarith [mul_le_mul h₂ h₁ (by norm_num) (by positivity)]

end
end Flagship.Containers.Routing.Universality
