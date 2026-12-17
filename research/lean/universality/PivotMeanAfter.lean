import PivotRatio

/-!
# Mean degree after deletion remains above the matching threshold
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


theorem centre_lower (hn : 2 ≤ n) (hs : s < n) (hx : (s:ℝ) ≤ a*n)
    (ha : 0 < a) (k : ℕ) :
    (1-2*a*k)*((n-1).choose k:ℝ) ≤ (n-s-1).choose k := by
  have hh : ((n-1).choose k:ℝ)*(n-1:ℝ) ≤ ((n-s-1).choose k:ℝ)*(n-1:ℝ) +
      s*(((n-1).choose k:ℝ)*k) := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (show 1 ≤ n by omega),
      Nat.sub_right_comm n s 1]
    exact_mod_cast choose_centres (show s ≤ n-1 by omega) k
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hxy : (s:ℝ) ≤ 2*a*(n-1:ℝ) := by nlinarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (n:ℝ)-1)
  linarith [mul_le_mul_of_nonneg_right hxy
    (by positivity : 0 ≤ ((n-1).choose k:ℝ)*k)]

theorem threshold_after (hn : 2 ≤ n) (hv : k+1 ≤ n-s)
    (hx : (s:ℝ) ≤ a*n) (ha : 0 < a)
    (hc : 0 < x) (ht : 2*a*k*(1+x) ≤ x/2) :
    (1+x/2)*meanUnit (n-s) k ≤ (1+x)*meanUnit n k := by
  have h₁ := centre_lower hn (by omega : s < n) hx ha k
  have h₂ : (1+x/2)*((n-1).choose k:ℝ) ≤ (1+x)*((n-s-1).choose k:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) ((n-1).choose k)),
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+x)]
  have h₃ : 0 < (n-s-1).choose k := Nat.choose_pos (by omega)
  have h₄ : 0 < (n-1).choose k := Nat.choose_pos (by omega)
  have h₅ : (1:ℝ) ≤ (n-s:ℕ) := by exact_mod_cast (show 1 ≤ n-s by omega)
  have h₆ : Real.log (n-s:ℕ) ≤ Real.log n :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le n s)
  unfold meanUnit
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul h₂ h₆ (Real.log_nonneg h₅)
    (by positivity : 0 ≤ (1+x)*((n-s-1).choose k:ℝ))]

end
end Flagship.Containers.Routing.Universality.Pivot
