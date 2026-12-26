import SplitGridCosts

/-!
# A discount for the complementary split on a fixed grid
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- A gain of one extra grid step on one branch compensates both discounts. -/
theorem discount_pair {K a b : ℝ} (hk : 1 ≤ K) (ha : 0 ≤ a) (hb : a + b = 1)
    (h₀ : a*(2*K+1) ≤ b) :
    1 + (2:ℝ)^(-(b/K)) ≤ 2 * (2:ℝ)^(-a) := by
  have hk' : 0 < K := by linarith
  have hb₁ : b ≤ 1 := by linarith
  have he : -(b/K) + a/K ≤ -a + -a := by
    rw [←neg_div,←add_div,div_le_iff₀ hk']
    linarith
  let z := (2:ℝ)^(-a)
  let y := (2:ℝ)^(-(b/K))
  let u := log 2 * a
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hu : 0 ≤ u := mul_nonneg hl.le ha
  have hu' : u ≤ 1/(2*K) := by
    rw [le_div_iff₀ (by positivity)]
    have hw : u ≤ a := by
      unfold u
      nlinarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_right hw hk'.le]
  have hz : 1-z ≤ u := by
    have hz' : z = exp (-u) := by
      unfold z u
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_neg]
    linarith [Real.add_one_le_exp (-u)]
  have hz₁ : z ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hy : 1/2 ≤ y := by
    have hg : -(1:ℝ) ≤ -(b/K) := by
      rw [neg_le_neg_iff,div_le_iff₀ hk']
      linarith
    have hn := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_one] at hn
    simpa [one_div] using hn
  have ht : y * (1 + u/K) ≤ z*z := by
    have he' : 1 + u/K ≤ (2:ℝ)^(a/K) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),←mul_div_assoc]
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (mul_le_mul_of_nonneg_left he' (by linarith : 0 ≤ y)).trans ?_
    unfold y z
    rw [←Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have hs : (1-z)*(1-z) ≤ y * (u/K) := by
    calc
      _ ≤ u*u := mul_le_mul hz hz (by linarith) hu
      _ ≤ u*(1/(2*K)) := mul_le_mul_of_nonneg_left hu' hu
      _ = (1/2)*(u/K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (div_nonneg hu hk'.le)
  change 1 + y ≤ 2*z
  linarith

theorem step_pair {K b H : ℝ} (hk : 1 ≤ K) (hb : b ≤ 1)
    (h₀ : (1-b)*(2*K+1) ≤ b) :
    (2:ℝ)^(H-b) + (2:ℝ)^(H-b*(1+1/K)) ≤ (2:ℝ)^H := by
  have he := discount_pair hk (sub_nonneg.mpr hb) (sub_add_cancel 1 b) h₀
  rw [show H-b*(1+1/K) = H-b + -(b/K) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  calc
    _ = (2:ℝ)^(H-b)*(1+2^(-(b/K))) := by ring
    _ ≤ (2:ℝ)^(H-b)*(2*2^(-(1-b))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [←mul_assoc, mul_right_comm,←Real.rpow_add (by norm_num : (0:ℝ) < 2),
        show H-b + -(1-b) = H-1 by ring,
        Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
      ring

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
