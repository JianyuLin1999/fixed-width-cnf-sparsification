import LocalBarrier
import BandCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit asymptotic conversion of the signed local tests. A hypothesis
about the graph-shadow count is displayed separately from the numeric facts. -/
namespace Phase9.Constants
open Finset Filter LocalBarrier
open scoped Classical
noncomputable def L (h : ℕ) : ℕ := ⌈200*Real.log h⌉₊
noncomputable def s (h : ℕ) : ℕ := 3*L h
noncomputable def u (h : ℕ) : ℝ := (h:ℝ)^(1/8:ℝ)

theorem eighth (h : ℕ) : (u h)^8=(h:ℝ) := by
  unfold u
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  norm_num

theorem eighth_four (h : ℕ) : (u h)^4=Real.sqrt h := by
  unfold u
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),Real.sqrt_eq_rpow]
  norm_num

theorem eventually_size : ∀ᶠ h : ℕ in atTop, 3≤s h ∧ s h≤h ∧ 3≤h ∧
    72≤u h ∧ (s h:ℝ)≤u h := by
  have cast : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have tPow : Tendsto u atTop atTop := (tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp cast
  have tl := (isLittleO_log_rpow_atTop (by norm_num : 0<(1/8:ℝ))).bound (by norm_num : 0<(1/1200:ℝ))
  filter_upwards [cast.eventually tl,tPow.eventually_ge_atTop 72,eventually_ge_atTop 3] with h hl hu hh
  have h1 : (1:ℝ)<h := by exact_mod_cast (by omega : 1<h)
  have lg := Real.log_pos h1
  have pos : 0<L h := Nat.ceil_pos.mpr (by positivity)
  have hnon : 0≤u h := by unfold u; positivity
  change ‖Real.log (h:ℝ)‖ ≤ 1/1200*‖u h‖ at hl
  rw [Real.norm_eq_abs,abs_of_pos lg,Real.norm_eq_abs,abs_of_nonneg hnon] at hl
  have ce := Nat.ceil_lt_add_one (show 0≤200*Real.log (h:ℝ) by positivity)
  change (L h:ℝ)<_ at ce
  have le : (s h:ℝ)≤u h := by unfold s;push_cast;linarith only [ce,hl,hu]
  have uh : u h≤(h:ℝ) := by
    exact (Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (1/8:ℝ)≤1)).trans_eq (Real.rpow_one _)
  exact ⟨by dsimp [s];omega,by exact_mod_cast le.trans uh,hh,hu,le⟩

theorem exponential (h : ℕ) (hpos : 1≤h) : ((47/48:ℝ)^(s h/3))*(h:ℝ) ≤ 1 := by
  have h1 : (1:ℝ)≤h := by exact_mod_cast hpos
  have hp : (0:ℝ)<h := lt_of_lt_of_le zero_lt_one h1
  have lg := Real.log_nonneg h1
  have p : (47/48:ℝ)≤Real.exp (-1/48:ℝ) := by linarith only [Real.add_one_le_exp (-1/48)]
  have ep := pow_le_pow_left₀ (by norm_num : 0≤(47/48:ℝ)) p (L h)
  rw [←Real.exp_nat_mul] at ep
  have ce : 200*Real.log h ≤ (L h:ℝ) := Nat.le_ceil _
  have neg : (L h:ℝ)*(-1/48) ≤ -Real.log h := by linarith
  have exp := ep.trans (Real.exp_le_exp.mpr neg)
  rw [Real.exp_neg,Real.exp_log hp] at exp
  have ix : s h/3=L h := by simp [s]
  rw [ix]
  calc
    _ ≤ (h:ℝ)⁻¹*h := mul_le_mul_of_nonneg_right exp hp.le
    _ = _ := inv_mul_cancel₀ hp.ne'

/-- Express the signed exception term relative to its full level without
dividing by binomial coefficients. -/
theorem eventually_risk : ∀ᶠ h : ℕ in atTop,
    4*Real.sqrt h*(riskTotal h (s h):ℝ) ≤ (h.choose (s h):ℝ) := by
  filter_upwards [eventually_size] with h ⟨hs,sh,hh,hu,su⟩
  have hh2 : 2≤h := by omega
  have base := risk_bound h (s h) hs sh
  have cast : ((h:ℝ)-2)*(riskTotal h (s h):ℝ) ≤ 9*(s h:ℝ)^3*(h.choose (s h):ℝ) := by
    exact_mod_cast (show ((h-2:ℕ):ℝ)*↑(riskTotal h (s h)) ≤ 9*(s h:ℝ)^3*↑(h.choose (s h)) by exact_mod_cast base) |>.trans_eq rfl
  have u1 : 1≤(u h)^7 := one_le_pow₀ (by linarith : (1:ℝ) ≤ u h)
  have z : 36*(u h)^7 ≤ (h:ℝ)-2 := by
    nlinarith only [eighth h,u1,mul_nonneg (sub_nonneg.mpr hu) (show 0≤(u h)^7 by positivity)]
  have small : 36*(s h:ℝ)^3*Real.sqrt h ≤ (h:ℝ)-2 := by
    rw [←eighth_four]
    calc
      _ ≤ 36*(u h)^3*(u h)^4 := by gcongr
      _ = 36*(u h)^7 := by ring
      _ ≤ _ := z
  have den : 0<(h:ℝ)-2 := by exact_mod_cast (show (2:ℝ)<h by exact_mod_cast (by omega : 2<h)) |> sub_pos.mpr
  apply le_of_mul_le_mul_left (a:=((h:ℝ)-2)) _ den
  nlinarith only [mul_le_mul_of_nonneg_left cast (show 0≤4*Real.sqrt h by positivity),
    mul_le_mul_of_nonneg_right small (show 0≤(h.choose (s h):ℝ) by positivity)]

/-- Once sparse shadow graphs have the displayed clique avoidance bound, all
their signed representative tests have uniform layer probability at most h^(-1/2). -/
theorem eventually_uniform : ∀ᶠ h : ℕ in atTop,
    ∀ (K : Finset (Finset (Fin h))) (N : Finset (Fin h) → Finset (Fin h)),
    (∀ P∈K,P.card≤2 ∧ (N P).card≤3 ∧ Disjoint P (N P)) →
    (((level (s h)).filter (avoids K)).card:ℝ) ≤
      2*((47/48:ℝ)^(s h/3))*(h.choose (s h):ℝ) →
    Real.sqrt h * (((level (s h)).filter (survives K N)).card:ℝ) ≤ (h.choose (s h):ℝ) := by
  filter_upwards [eventually_size,eventually_risk,eventually_ge_atTop 64] with h ⟨hs,_,_,_,_⟩ hr h64
  intro K N bounds cliques
  have tst := uniform_test K N (s h) hs bounds
  rw [Fintype.card_fin] at tst
  have ht : (((level (s h)).filter (survives K N)).card:ℝ) ≤
      (((level (s h)).filter (avoids K)).card:ℝ)+(riskTotal h (s h):ℝ) := by exact_mod_cast tst
  have he := exponential h (by omega)
  have root8 : (8:ℝ)≤Real.sqrt h := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast h64)
  have e0 := sq_nonneg (Real.sqrt h)
  have rootpos : 0<Real.sqrt h := by linarith
  let A : ℝ := (47/48:ℝ)^(s h/3)
  have ds : 8*A*Real.sqrt h ≤ 1 := by
    have coef : 8*Real.sqrt h ≤ (h:ℝ) := by nlinarith [Real.sq_sqrt (by positivity : 0≤(h:ℝ))]
    exact (show 8*A*Real.sqrt h≤A*h by nlinarith only [mul_le_mul_of_nonneg_left coef (show 0≤A by dsimp [A];positivity)]).trans he
  change _≤2*A*_ at cliques
  apply le_trans (mul_le_mul_of_nonneg_left ht rootpos.le)
  nlinarith only [hr,mul_le_mul_of_nonneg_left cliques rootpos.le,
    mul_le_mul_of_nonneg_right ds (show 0≤(h.choose (s h):ℝ) by positivity),
    (show 0≤(h.choose (s h):ℝ) by positivity)]
end Phase9.Constants

namespace Phase9.Constants
open Finset Filter LocalBarrier BandCount
open scoped Classical
/-- Full local bound: no assumptions on the s-layer clique density are needed.
The triple obstruction is the actual observable used by the prefix bound. -/
theorem eventually_thin : ∀ᶠ h : ℕ in atTop,
    ∀ (K : Finset (Finset (Fin h))) (N : Finset (Fin h) → Finset (Fin h)),
    (∀ P∈K,P.card≤2 ∧ (N P).card≤3 ∧ Disjoint P (N P)) →
    (level (V:=Fin h) 3).card ≤ 24*((level 3).filter (fun e => ¬avoids K e)).card →
    Real.sqrt h * (((level (s h)).filter (survives K N)).card:ℝ) ≤ (h.choose (s h):ℝ) := by
  filter_upwards [eventually_uniform,eventually_size] with h uniform ⟨_,_,_,hu,su⟩
  intro K N valid bad
  have split := card_filter_add_card_filter_not (s:=level (V:=Fin h) 3) (fun e=>avoids K e)
  change ((level 3).filter (avoids K)).card+((level 3).filter (fun e => ¬avoids K e)).card=(level (V:=Fin h) 3).card at split
  have small : 24*(allowed K 3).card ≤ 23*h.choose 3 := by
    change 24*((level 3).filter (avoids K)).card ≤ _
    have full : (level (V:=Fin h) 3).card=h.choose 3 := by simp [level]
    omega
  have huu : 1002≤(u h)^7 := (show (1002:ℝ)≤72^7 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hu 7)
  have grow : 1000*(s h)+2 ≤ h := by
    have z := mul_le_mul_of_nonneg_right huu (show 0≤u h by linarith)
    have zz : 1000*(s h:ℝ)+2≤(h:ℝ) := by nlinarith only [z,hu,su,eighth h]
    exact_mod_cast zz
  have band := band_sparse K (L h) (by simpa using small) (by simpa [s] using grow)
  apply uniform K N valid
  have b : (((level (s h)).filter (avoids K)).card:ℝ) ≤ (47/48:ℝ)^(s h/3)*(h.choose (s h):ℝ) := by
    simpa [s,allowed] using band
  exact b.trans (by nlinarith only [show 0 ≤ (47/48:ℝ)^(s h/3)*(h.choose (s h):ℝ) by positivity])
end Phase9.Constants
