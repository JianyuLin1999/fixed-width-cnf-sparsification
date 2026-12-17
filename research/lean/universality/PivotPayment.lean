import PivotChance

/-!
# Cancellation of the residual size in the sample estimate
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}


theorem tariff_sample (hm : 0 < m) (hn : 0 < n) (hs : k+i ≤ j) (Δ : ℕ) :
    tariff m Δ k j * ((m:ℝ)/n)^i ≤ scale Δ ^ j / (n:ℝ)^i := by
  have hk := scale_pos Δ
  have h : (m:ℝ)^k * m^i ≤ (m:ℝ)^j := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast hm) hs
  unfold tariff
  rw [div_pow,div_pow]
  calc
    _ = scale Δ ^ j * ((m:ℝ)^k * m^i) / m^j / n^i := by ring
    _ ≤ scale Δ ^ j * (m:ℝ)^j / m^j / n^i := by gcongr
    _ = _ := by have hm' : (m:ℝ) ≠ 0 := by positivity
                field_simp

theorem count_poly (hh : j ≤ 2*h) : (j:ℝ)+1 ≤ 3^h := by
  exact_mod_cast (show j + 1 ≤ 3^h by
    refine le_trans (Nat.add_le_add_right hh _) ?_
    clear hh
    induction h with
    | zero => decide
    | succ h ih =>
      rw [pow_succ]
      omega)

def overhead (Δ : ℕ) := 3 * (2 * scale Δ)^2

theorem overhead_pos (Δ : ℕ) : 0 < overhead Δ := by
  unfold overhead
  have := scale_pos Δ
  positivity

theorem overhead_bound (hh : j ≤ 2*h) (Δ : ℕ) :
    ((j:ℝ)+1) * 2^j * scale Δ ^ j ≤ overhead Δ ^ h := by
  rw [mul_assoc,←mul_pow,overhead,mul_pow 3 _ h,←pow_mul]
  have hs : 1 ≤ 2 * scale Δ := by unfold scale; linarith [Nat.cast_nonneg (α:=ℝ) Δ]
  exact mul_le_mul (count_poly hh) (pow_le_pow_right₀ hs hh)
    (pow_nonneg (by linarith) _) (by positivity)

end
end Flagship.Containers.Routing.Universality.Pivot
