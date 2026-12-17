import PivotUpper

/-!
# The clique isolation scale and its elementary bounds
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


def meanUnit (n k : ℕ) : ℝ := Real.log n / ((n-1).choose k:ℝ)

def critical (n Δ : ℕ) : ℝ := meanUnit n Δ ^ (((Δ+1).choose 2:ℝ)⁻¹)

theorem mean_nn (hn : 0 < n) (k : ℕ) : 0 ≤ meanUnit n k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg _)

theorem crit_nn (hn : 0 < n) (Δ : ℕ) : 0 ≤ critical n Δ :=
  Real.rpow_nonneg (mean_nn hn _) _

theorem crit_pow (hn : 0 < n) (hΔ : 2 ≤ Δ) :
    critical n Δ ^ ((Δ+1).choose 2) = meanUnit n Δ :=
  Real.rpow_inv_natCast_pow (mean_nn hn _) (Nat.choose_pos (by omega)).ne'

theorem rate_pow (hn : 0 < n) (Δ : ℕ) :
    rate n (exponent (Δ+1)) ^ ((Δ+1).choose 2) = ((n:ℝ)^Δ)⁻¹ := by
  rw [rate,←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),←Real.rpow_natCast,
    ←Real.rpow_neg (by positivity)]
  congr 1
  unfold exponent
  push_cast
  field_simp
  linarith [choose_formula Δ]

theorem root_lower (hΔ : 2 ≤ Δ) (hn : Δ+1 ≤ n) (hl : 1 ≤ Real.log n) :
    rate n (exponent (Δ+1)) ≤ critical n Δ := by
  have h : 0 < n := by omega
  apply (pow_le_pow_iff_left₀ (rate_pos h _).le (crit_nn h Δ)
    (show (Δ+1).choose 2 ≠ 0 from (Nat.choose_pos (by omega)).ne')).mp
  rw [rate_pow h,crit_pow h hΔ,meanUnit,inv_eq_one_div]
  have hp : 0 < (n-1).choose Δ := Nat.choose_pos (by omega)
  refine div_le_div₀ (by linarith) hl (by positivity) ?_
  exact_mod_cast (Nat.choose_le_pow _ Δ).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _)

def fudge (k : ℕ) := (2:ℝ)^k * k.factorial

theorem binomial_lower (hn : 2*k+1 ≤ n) :
    (n:ℝ)^k ≤ fudge k * (n-1).choose k := by
  have h := Nat.pow_sub_le_descFactorial (n-1) k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have ht : n^k ≤ 2^k*(k.factorial*(n-1).choose k) := (Nat.pow_le_pow_left (show n ≤ 2*(n-1+1-k) by omega) k).trans
    (by rw [mul_pow];exact Nat.mul_le_mul_left _ h)
  unfold fudge
  rw [mul_assoc]
  exact_mod_cast ht

end
end Flagship.Containers.Routing.Universality.Pivot
