import PivotPayment

/-!
# Using the one-density saving to absorb constants
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}


def rate (n : ℕ) (x : ℝ) := (n:ℝ)^(-x)

theorem rate_pos (hn : 0 < n) (x : ℝ) : 0 < rate n x := by
  unfold rate
  positivity

theorem rate_add (hn : 0 < n) (x y : ℝ) :
    rate n (x+y) = rate n x * rate n y := by
  unfold rate
  rw [neg_add,Real.rpow_add (by positivity : (0:ℝ) < n)]

theorem pay (hn : 0 < n) (hh : 0 < h) (hi : (α+3*η)*h ≤ i)
    (hu : u ≤ 1) (hx : overhead Δ * rate n η ≤ u) :
    overhead Δ ^ h / (n:ℝ)^i ≤ u * rate n (α+2*η)^h := by
  have hx' := overhead_pos Δ
  have hy := rate_pos hn η
  have hu' := (mul_pos hx' hy).le.trans hx
  have hi' : ((n:ℝ)^i)⁻¹ ≤ rate n (α+3*η)^h := by
    rw [rate,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),←Real.rpow_natCast,
      ←Real.rpow_neg (by positivity : (0:ℝ) ≤ n)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hi' (by positivity)).trans ?_
  rw [show α+3*η=η+(α+2*η) by ring,rate_add hn,mul_pow,←mul_assoc,←mul_pow]
  have hv := rate_pos hn (α+2*η)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) hx h).trans (pow_le_of_le_one hu' hu hh.ne')

end
end Flagship.Containers.Routing.Universality.Pivot
