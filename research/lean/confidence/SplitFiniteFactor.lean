import SplitGridCosts

/-!
# The cost of a label outside both rows with a reduced exponent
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

theorem discount_numeric {b : ℝ} (hb : 11/12 ≤ b) :
    (2:ℝ)^(-b) ≤ 53/100 ∧ 259/100 ≤ (2:ℝ)^((3/2)*b) := by
  constructor
  · refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show -b ≤ -(11/12:ℝ) by linarith)).trans ?_
    apply le_of_pow_le_pow_left₀ (show 12 ≠ 0 by decide) (by norm_num)
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show (11:ℝ)/8 ≤ (3/2)*b by linarith))
  apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem discount_tangent {b H : ℝ} (hb : 11/12 ≤ b) (hx : 3/2 ≤ x) :
    (1+x)*(2:ℝ)^(H-b*x) ≤ (5/2)*(2:ℝ)^(H-(3/2)*b) := by
  have he : 1 ≤ (5/2)*log 2*b := by
    nlinarith [Real.log_two_gt_d9]
  have ht : 1+x ≤ (5/2)*(2:ℝ)^(b*(x-3/2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hx),
      Real.add_one_le_exp (log 2*(b*(x-3/2)))]
  calc
    _ ≤ (5/2)*(2:ℝ)^(b*(x-3/2))*2^(H-b*x) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by
      rw [mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ) < 2),
        show b*(x-3/2)+(H-b*x)=H-(3/2)*b by ring]

theorem discount_strict {a b c H : ℝ} (hb : 11/12 ≤ b) (hb' : b ≤ 1) (hx : 1 ≤ x)
    (ha : a ≤ (2:ℝ)^(H-b*x)) (hc : c ≤ (2:ℝ)^(H-b*x))
    (hi : (2-x)*c ≤ (2:ℝ)^(H-b*(x+1))) :
    a+x*c ≤ (2:ℝ)^H := by
  let L := (2:ℝ)^(H-(3/2)*b)
  have hp : 0 < L := by unfold L;positivity
  obtain ⟨hu,hv⟩ := discount_numeric hb
  have hz : 259/100*L ≤ (2:ℝ)^H := by
    refine (mul_le_mul_of_nonneg_right hv hp.le).trans_eq ?_
    unfold L
    rw [←Real.rpow_add (by norm_num : (0:ℝ) < 2),add_sub_cancel]
  rcases le_total (3/2) x with hh|hh
  · have hg : (1+x)*(2:ℝ)^(H-b*x) ≤ 5/2*L := discount_tangent hb hh
    linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ x)]
  have hs : (2:ℝ)^(H-b*x) ≤ (1+(3/2-x))*L := by
    have he := chord (show 0 ≤ b*(3/2-x) by
      apply mul_nonneg <;> linarith) (by nlinarith)
    have ht : (2:ℝ)^(b*(3/2-x)) ≤ 1+(3/2-x) := by
      linarith [mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hh)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hp.le)
    unfold L
    rw [←Real.rpow_add (by norm_num : (0:ℝ) < 2),
      show b*(3/2-x)+(H-(3/2)*b)=H-b*x by ring]
  have hr : (2:ℝ)^(H-b*(x+1)) ≤ (53/100)*((1+(3/2-x))*L) := by
    rw [show H-b*(x+1) = -b + (H-b*x) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul hu hs (by positivity) (by norm_num)
  have hy : c ≤ (106/100)*L := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 2-x)
    linarith [mul_le_mul_of_nonneg_right hh hp.le]
  linarith [mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_right hh hp.le]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
