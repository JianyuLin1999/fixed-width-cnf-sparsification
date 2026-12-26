import SplitFiniteFactor

/-!
# Numerical bounds for a split with two complementary rows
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

variable {a b p q H L M u v : ℝ}

theorem spread_half :
    (2:ℝ)^(H-11/12) ≤ 53/100*(2:ℝ)^H := by
  rw [show H-11/12 = -(11/12)+H by ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right
    (discount_numeric (le_refl (11/12:ℝ))).1 (by positivity)

theorem spread_two :
    (2:ℝ)^(H-(11/12)*2) ≤ 29/100*(2:ℝ)^H := by
  rw [show H-(11/12)*2 = H-11/12-11/12 by ring]
  refine spread_half.trans ?_
  have he := mul_le_mul_of_nonneg_left (spread_half (H:=H))
    (show (0:ℝ) ≤ 53/100 by norm_num)
  linarith [show 0 < (2:ℝ)^H by positivity]

/-- A large child needs a substantial weight of exact rows. -/
theorem spread_charge (hL : 0 < L) (hM : M ≤ 29/100*L)
    (hb : 47/100*L < b) (hx : 1 ≤ x) (hc : b ≤ q*b+(x-q)*M) :
    1-q ≤ 2*(x-1) := by
  have ht : M ≤ 2*(b-M) := by linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < b-M)
  linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hx)]

/-- The two chords on [-1,0] and [0,1] give a common affine upper bound. -/
theorem spread_chord (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (2:ℝ)^(-(11/12)*u+v/6) ≤ 1-(11/24)*u+v/6 := by
  let r := -(11/12)*u+v/6
  change (2:ℝ)^r ≤ _
  rcases le_total 0 r with hr|hr
  · refine (chord hr (by unfold r;linarith)).trans ?_
    unfold r
    linarith
  have he := chord (show 0 ≤ r+1 by unfold r;linarith) (by linarith)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one] at he
  unfold r at *
  linarith

theorem spread_side (hx : 1 ≤ x) (hx' : x ≤ 2) (hy : 1 ≤ s) (hy' : s ≤ 2)
    (hp : 1-p ≤ 2*(s-1)) :
    (2:ℝ)^(H-(11/12)*x-p/12) ≤
      (2:ℝ)^H/2*(1-(11/24)*(x-1)+(s-1)/6) := by
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show H-(11/12)*x-p/12 ≤ H-1+(-(11/12)*(x-1)+(s-1)/6) by linarith)) ?_
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  exact mul_le_mul_of_nonneg_left
    (spread_chord (by linarith) (by linarith) (by linarith) (by linarith))
    (by positivity)

theorem spread_pair {y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : a ≤ (2:ℝ)^(H-(11/12)*x-p/12))
    (hb : b ≤ (2:ℝ)^(H-(11/12)*y-q/12))
    (hca : a ≤ p*a+(y-p)*(2:ℝ)^(H-(11/12)*2))
    (hcb : b ≤ q*b+(x-q)*(2:ℝ)^(H-(11/12)*2)) :
    a+b ≤ (2:ℝ)^H := by
  by_contra! he
  have hL : 0 < (2:ℝ)^H := by positivity
  have hM := spread_two (H:=H)
  have ha' := ha.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show H-(11/12)*x-p/12 ≤ H-11/12 by linarith)).trans spread_half)
  have hb' := hb.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show H-(11/12)*y-q/12 ≤ H-11/12 by linarith)).trans spread_half)
  have h₁ : 47/100*(2:ℝ)^H < a := by linarith only [he,hb']
  have h₂ : 47/100*(2:ℝ)^H < b := by linarith only [he,ha']
  have hx' : x ≤ 2 := by
    by_contra! h
    have hh := ha.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show H-(11/12)*x-p/12 ≤ H-(11/12)*2 by linarith only [hp,h]))
    linarith only [hh,hM,h₁,hL]
  have hy' : y ≤ 2 := by
    by_contra! h
    have hh := hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show H-(11/12)*y-q/12 ≤ H-(11/12)*2 by linarith only [hq,h]))
    linarith only [hh,hM,h₂,hL]
  have ht := ha.trans (spread_side hx hx' hy hy' (spread_charge hL hM h₁ hy hca))
  have hs := hb.trans (spread_side hy hy' hx hx' (spread_charge hL hM h₂ hx hcb))
  linarith only [he,ht,hs,mul_le_mul_of_nonneg_left hx hL.le,
    mul_le_mul_of_nonneg_left hy hL.le]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
