import Assembled
import BandCount
import Mathlib.Analysis.SpecificLimits.Normed

/-! The parameter family h=u^16 has uniform test density at most u^(-8).
All variables in the eventual quantifier are actual vertices of Fin (u^16). -/
namespace Phase9.PureThin
open Finset Filter LocalBarrier BandCount Assembled
open scoped Classical
private theorem shadow : ∀ᶠ u : ℕ in atTop, (u:ℝ)^8*(47/48:ℝ)^u ≤ 1/2 := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 8 (r:=(48/47:ℝ)) (by norm_num)
  filter_upwards [lim.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with u hu
  have eq : (47/48:ℝ)=(48/47:ℝ)⁻¹ := by norm_num
  simpa only [eq,inv_pow,div_eq_mul_inv] using hu

theorem eventually_pure_thin : ∀ᶠ u : ℕ in atTop,
    Thin (Fin (u^16)) (3*u) (((u^16).choose (3*u))/u^8) := by
  filter_upwards [shadow,eventually_ge_atTop 10000] with u half large
  have u1 : 1≤u := by omega
  have up : 0<u := by omega
  have sq : 10000*u ≤ u^2 := by nlinarith only [Nat.mul_le_mul_right u large]
  have grow : 1000*(3*u)+2≤u^16 := by
    have cmp := Nat.pow_le_pow_right u1 (by decide : 2≤16)
    omega
  have hs : 3≤3*u := by omega
  have sh : 3*u≤u^16 := by omega
  intro K N bounds bad
  have split := card_filter_add_card_filter_not (s:=level (V:=Fin (u^16)) 3) (fun e=>avoids K e)
  change ((level 3).filter (avoids K)).card+((level 3).filter (fun e=>¬avoids K e)).card=
    (level (V:=Fin (u^16)) 3).card at split
  have small : 24*(allowed K 3).card ≤ 23*(u^16).choose 3 := by
    have full : (level (V:=Fin (u^16)) 3).card=(u^16).choose 3 := by simp [level]
    change 24*((level 3).filter (avoids K)).card≤_
    omega
  have band := band_sparse K u (by simpa using small) (by simpa using grow)
  have risk := risk_bound (u^16) (3*u) hs sh
  have rineq : 2*u^8*riskTotal (u^16) (3*u) ≤ (u^16).choose (3*u) := by
    have coef : 2*u^8*(9*(3*u)^3) ≤ u^16-2 := by
      have cmp := Nat.pow_le_pow_right u1 (by decide : 12≤16)
      have one : 1≤u^11 := Nat.one_le_pow 11 u up
      have big := Nat.mul_le_mul_right (u^11) large
      have form : 486*u^11+2 ≤ u^12 := by nlinarith only [big,one]
      rw [show 2*u^8*(9*(3*u)^3)=486*u^11 by ring]
      omega
    have denom : 0<u^16-2 := by omega
    apply Nat.le_of_mul_le_mul_left (c:=u^16-2) _ denom
    nlinarith only [Nat.mul_le_mul_left (2*u^8) risk,Nat.mul_le_mul_right ((u^16).choose (3*u)) coef]
  have ub := uniform_test K N (3*u) hs bounds
  simp only [Fintype.card_fin] at ub band
  apply (Nat.le_div_iff_mul_le (pow_pos up 8)).mpr
  let T := ((level (3*u)).filter (survives K N)).card
  let B := (allowed K (3*u)).card
  let X := (u^16).choose (3*u)
  have a : (T:ℝ)≤(B:ℝ)+(riskTotal (u^16) (3*u):ℝ) := by exact_mod_cast ub
  have b : (B:ℝ)≤(47/48:ℝ)^u*(X:ℝ) := by exact_mod_cast band
  have rr : 2*(u:ℝ)^8*(riskTotal (u^16) (3*u):ℝ)≤(X:ℝ) := by exact_mod_cast rineq
  have fin : (T:ℝ)*(u:ℝ)^8≤(X:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left a (show 0≤(u:ℝ)^8 by positivity),
      mul_le_mul_of_nonneg_left b (show 0≤(u:ℝ)^8 by positivity),
      mul_le_mul_of_nonneg_right half (show 0≤(X:ℝ) by positivity),rr]
  exact_mod_cast fin
end Phase9.PureThin
