import SplitSpreadSlope

/-!
# Complementary rows under an edit penalty
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Real
noncomputable section

theorem edit_chord {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (2:ℝ)^(-(2/3)*u+v/3) ≤ 1-(1/3)*u+v/3 := by
  let r := -(2/3)*u+v/3
  change (2:ℝ)^r ≤ _
  rcases le_total 0 r with hr|hr
  · refine (chord hr (by unfold r;linarith)).trans ?_
    unfold r
    linarith
  have he := chord (show 0 ≤ r+1 by unfold r;linarith) (by linarith)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one] at he
  unfold r at *
  linarith

theorem edit_pair {a b H x y p q : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : a ≤ (2:ℝ)^(H-(11/12)*x))
    (hb : b ≤ (2:ℝ)^(H-(11/12)*y))
    (hca : a ≤ p*a+(y-p)*(2:ℝ)^(H-(11/12)*2))
    (hcb : b ≤ q*b+(x-q)*(2:ℝ)^(H-(11/12)*2))
    (better : x ≤ 2 → y ≤ 2 → let R := x-1+(y-1)+(x-q)+(y-p)
      a ≤ (2:ℝ)^(H-x+R/12) ∧ b ≤ (2:ℝ)^(H-y+R/12)) :
    a+b ≤ (2:ℝ)^H := by
  by_contra! he
  have hL : 0 < (2:ℝ)^H := by positivity
  have hM := spread_two (H:=H)
  have ha' := ha.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show H-(11/12)*x ≤ H-11/12 by linarith only [hx])).trans spread_half)
  have hb' := hb.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show H-(11/12)*y ≤ H-11/12 by linarith only [hy])).trans spread_half)
  have h₁ : 47/100*(2:ℝ)^H < a := by linarith only [he,hb']
  have h₂ : 47/100*(2:ℝ)^H < b := by linarith only [he,ha']
  have hx' : x ≤ 2 := by
    by_contra! h
    have hh := ha.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show H-(11/12)*x ≤ H-(11/12)*2 by linarith only [h]))
    linarith only [hh,hM,h₁,hL]
  have hy' : y ≤ 2 := by
    by_contra! h
    have hh := hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show H-(11/12)*y ≤ H-(11/12)*2 by linarith only [h]))
    linarith only [hh,hM,h₂,hL]
  let R := x-1+(y-1)+(x-q)+(y-p)
  have hR : R ≤ min (2+2*((x-1)+(y-1))) (4*((x-1)+(y-1))) := by
    unfold R
    exact le_min (by linarith only [hp,hq])
      (by linarith only [spread_charge hL hM h₁ hy hca,spread_charge hL hM h₂ hx hcb])
  have hr := hR.trans (min_le_right _ _)
  have side {u v : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) (hv : 1 ≤ v) (hv' : v ≤ 2)
      (hr : R ≤ 4*((u-1)+(v-1))) :
      (2:ℝ)^(H-u+R/12) ≤ (2:ℝ)^H/2*(1-(1/3)*(u-1)+(v-1)/3) := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show H-u+R/12 ≤ H-1+(-(2/3)*(u-1)+(v-1)/3) by linarith only [hr])) ?_
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (edit_chord (by linarith) (by linarith) (by linarith) (by linarith)) (by positivity)
  obtain ⟨hu,hv⟩ := better hx' hy'
  have ht := hu.trans (side hx hx' hy hy' hr)
  have hs := hv.trans (side hy hy' hx hx' (by rwa [add_comm (y-1)]))
  linarith only [he,ht,hs]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
