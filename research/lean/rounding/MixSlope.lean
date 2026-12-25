import RoundLinear

/-!
# The concavity bound for one Bernoulli coordinate
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def increment (t x : ℝ) := -log (1-t+t*x)

theorem inc_nonneg (ht : 0 ≤ t) (hu : t < 1) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ increment t x :=
  neg_nonneg.mpr (log_nonpos (by nlinarith) (by nlinarith))

theorem inc_slope (ht : 0 ≤ t) (hu : t < 1) (hy : 0 < y) (hx : y ≤ x) (hi : x ≤ 1) :
    increment t y * (-log x) ≤ (-log y) * increment t x := by
  have hp := hy.trans_le hx
  rcases (hx.trans hi).eq_or_lt with he|he
  · have hx' : x = 1 := by linarith
    simp [he,hx']
  have hl := log_neg hy he
  let u := log x / log y
  have hu₀ : 0 ≤ u := div_nonneg_of_nonpos (log_nonpos hp.le hi) hl.le
  have hu₁ : u ≤ 1 := (div_le_iff_of_neg hl).mpr (by simpa using Real.log_le_log hy hx)
  have hc := (Real.concaveOn_rpow hu₀ hu₁).2
    (show (1:ℝ) ∈ Set.Ici 0 by simp) (show y ∈ Set.Ici 0 from hy.le)
    (show 0 ≤ 1-t by linarith) ht (by ring)
  have heq : log y * u = log x := mul_div_cancel₀ _ hl.ne
  have hx' : y ^ u = x := by rw [Real.rpow_def_of_pos hy,heq,exp_log hp]
  simp only [smul_eq_mul,mul_one,Real.one_rpow,hx'] at hc
  have hh := Real.log_le_log (show 0 < 1-t+t*x by nlinarith) hc
  rw [Real.log_rpow (show 0 < 1-t+t*y by nlinarith)] at hh
  unfold increment
  have hm := mul_le_mul_of_nonpos_left hh hl.le
  rw [← mul_assoc,heq] at hm
  linarith

end
end Flagship.Containers.Routing.Rounding.Mixture
