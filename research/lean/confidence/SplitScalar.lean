import SpectrumGraph

/-!
# A uniform loss for a noncomplementary pair
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

theorem chord (hx : 0 ≤ x) (hx' : x ≤ 1) : (2:ℝ)^x ≤ 1+x := by
  have he := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (log 2))
    (sub_nonneg.mpr hx') hx (show 1-x+x=1 by ring)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm]
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  linarith

theorem tangent (hs : 1 ≤ s) (hx : s ≤ x) :
    (1+x)*(2:ℝ)^(T-x) ≤ (1+s)*2^(T-s) := by
  have he : x-s ≤ (1+s) * (log 2 * (x-s)) := by
    have hh : 1 ≤ (1+s)*log 2 := by
      nlinarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx)]
  have h : 1+x ≤ (1+s)*(2:ℝ)^(x-s) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log 2 * (x-s)))
      (by linarith : 0 ≤ 1+s)]
  calc
    _ ≤ (1+s)*2^(x-s)*2^(T-x) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 2
      ring

theorem basic (hx : 1 ≤ x) : (1+x)*(2:ℝ)^(T-x) ≤ 2^T := by
  refine (tangent (s:=1) le_rfl hx).trans_eq ?_
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  ring

def cut (T : ℝ) : ℝ := (5/2) * (2:ℝ)^(T-3/2)

theorem scaled (hx : 1 ≤ x) (ha : a ≤ (2:ℝ)^(T-x)) (hb : b ≤ (2:ℝ)^(T-x))
    (h : (2-x)*b ≤ (2:ℝ)^(T-x-1)) : a+x*b ≤ cut T := by
  unfold cut
  have hx₀ : 0 ≤ x := by linarith
  rcases le_total (3/2) x with hx'|hx'
  · refine le_trans ?_ ((tangent (T:=T) (s:=3/2) (by norm_num) hx').trans_eq ?_)
    · linarith [mul_le_mul_of_nonneg_left hb hx₀]
    · norm_num
  have hc : (2:ℝ)^(T-x) ≤ (1+(3/2-x)) * 2^(T-3/2) := by
    rw [show T-x = (3/2-x)+(T-3/2) by ring,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (chord (by linarith) (by linarith)) (by positivity)
  have hb' : b ≤ (2:ℝ)^(T-3/2) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2) (T-x) 1, Real.rpow_one] at h
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 2-x)
    linarith [mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ (2:ℝ)^(T-3/2))]
  linarith [mul_le_mul_of_nonneg_left hb' hx₀]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
