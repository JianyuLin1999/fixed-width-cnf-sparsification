import KThinBand
import KThinRisk
import Mathlib.Analysis.SpecificLimits.Normed

/-! On the actual parameter family of the paper, a good signed test passes
at most a 1/u^8 fraction of the entire uniform layer, for every fixed k≥2. -/
namespace FixedWidthKernel.Thin
open Finset Filter Phase9.LocalBarrier Phase9.BandCount
open scoped Classical

set_option linter.dupNamespace false in
def Thin (V : Type*) [Fintype V] [DecidableEq V] (k s m0 : ℕ) : Prop :=
  ∀ (K : Finset (Finset V)) (N : Finset V → Finset V),
    (∀ P∈K, P.card≤k-1 ∧ (N P).card≤k ∧ Disjoint P (N P)) →
    (level (V:=V) k).card ≤ 24*((level k).filter (fun e => ¬avoids K e)).card →
    ((level s).filter (survives K N)).card≤m0

private theorem shadow : ∀ᶠ u : ℕ in atTop, (u:ℝ)^8*(47/48:ℝ)^u ≤ 1/2 := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 8 (r:=(48/47:ℝ)) (by norm_num)
  filter_upwards [lim.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with u hu
  have eq : (47/48:ℝ)=(48/47:ℝ)⁻¹ := by norm_num
  simpa only [eq,inv_pow,div_eq_mul_inv] using hu

private theorem scales (k u : ℕ) (up : 1≤u) (a : 47*k^2+k≤u) (b : 2*k^2*k^k+k≤u) :
    47*(k*u)*k + k ≤ u^(k+12) ∧
    2*u^8*(k^2*(k*u)^k) + k ≤ u^(k+12) := by
  constructor
  · calc
      47*(k*u)*k+k ≤ (47*k^2+k)*u := by
        have := Nat.le_mul_of_pos_right k up
        nlinarith only [this]
      _ ≤ u*u := Nat.mul_le_mul_right _ a
      _ = u^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right up (by omega)
  · calc
      2*u^8*(k^2*(k*u)^k)+k = (2*k^2*k^k)*u^(k+8)+k := by rw [mul_pow,pow_add]; ring
      _ ≤ (2*k^2*k^k+k)*u^(k+8) := by
        have pos : 0<u^(k+8) := pow_pos up _
        have := Nat.le_mul_of_pos_right k pos
        nlinarith only [this]
      _ ≤ u*u^(k+8) := Nat.mul_le_mul_right _ b
      _ = u^(k+8+1) := by rw [pow_succ];ring
      _ ≤ _ := Nat.pow_le_pow_right up (by omega)

theorem eventually_thin (k : ℕ) (hk : 2≤k) : ∀ᶠ u : ℕ in atTop,
    Thin (Fin (u^(k+12))) k (k*u) (((u^(k+12)).choose (k*u))/u^8) := by
  filter_upwards [shadow,eventually_ge_atTop 2,eventually_ge_atTop (47*k^2+k),
    eventually_ge_atTop (2*k^2*k^k+k)] with u half hu large cost
  have up : 0<u := by omega
  obtain ⟨grow,coef⟩ := scales k u up large cost
  have ks : k≤k*u := Nat.le_mul_of_pos_right _ up
  have sh : k*u ≤ u^(k+12) := by
    have p : k*u ≤ 47*(k*u) := Nat.le_mul_of_pos_left _ (by decide)
    have q : 47*(k*u) ≤ 47*(k*u)*k := Nat.le_mul_of_pos_right _ (by omega)
    omega
  intro K N bounds bad
  have split := card_filter_add_card_filter_not (s:=level (V:=Fin (u^(k+12))) k) (fun e=>avoids K e)
  change ((level k).filter (avoids K)).card+((level k).filter (fun e=>¬avoids K e)).card=
    (level (V:=Fin (u^(k+12))) k).card at split
  have small : 24*(allowed K k).card ≤ 23*(u^(k+12)).choose k := by
    have full : (level (V:=Fin (u^(k+12))) k).card=(u^(k+12)).choose k := by simp [level]
    change 24*((level k).filter (avoids K)).card≤_
    omega
  have band : ((allowed K (k*u)).card:ℝ) ≤ (47/48:ℝ)^u * ((u^(k+12)).choose (k*u):ℕ) := by
    obtain ⟨w,rfl⟩ : ∃ w, k=w+1 := ⟨k-1,by omega⟩
    simpa only [Fintype.card_fin, Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd,
      show 2*(23:ℝ)+1=47 by norm_num, show 2*(23:ℝ)+2=48 by norm_num] using
      (FixedWidthKernel.Thin.band_sparse K w u 23 (by simpa using small)
        (by simp only [Fintype.card_fin, Nat.reduceMul, Nat.reduceAdd]; omega))
  have risk := risk_bound k (u^(k+12)) (k*u) (by omega) ks sh
  have rr : 2*u^8*riskTotalK k (u^(k+12)) (k*u) ≤ (u^(k+12)).choose (k*u) := by
    have den : 0<u^(k+12)-k := by
      have : 0<2*u^8*(k^2*(k*u)^k) := by positivity
      omega
    apply Nat.le_of_mul_le_mul_left (c:=u^(k+12)-k) _ den
    have cc : 2*u^8*(k^2*(k*u)^k) ≤ u^(k+12)-k := by omega
    nlinarith only [Nat.mul_le_mul_left (2*u^8) risk,
      Nat.mul_le_mul_right ((u^(k+12)).choose (k*u)) cc]
  have bound := uniform_test K N k (k*u) ks (fun P hp=>by
    obtain ⟨bc,nb,ds⟩ := bounds P hp
    exact ⟨by omega,nb,ds⟩)
  simp only [Fintype.card_fin] at bound
  apply (Nat.le_div_iff_mul_le (pow_pos up 8)).mpr
  let T := ((level (k*u)).filter (survives K N)).card
  let B := (allowed K (k*u)).card
  let X := ((u^(k+12)).choose (k*u))
  have xa : (T:ℝ)≤(B:ℝ)+(riskTotalK k (u^(k+12)) (k*u):ℝ) := by exact_mod_cast bound
  have xb : (B:ℝ)≤(47/48:ℝ)^u*(X:ℝ) := by exact_mod_cast band
  have xc : 2*(u:ℝ)^8*(riskTotalK k (u^(k+12)) (k*u):ℝ)≤(X:ℝ) := by exact_mod_cast rr
  have fin : (T:ℝ)*(u:ℝ)^8≤(X:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left xa (show 0≤(u:ℝ)^8 by positivity),
      mul_le_mul_of_nonneg_left xb (show 0≤(u:ℝ)^8 by positivity),
      mul_le_mul_of_nonneg_right half (show 0≤(X:ℝ) by positivity),xc]
  exact_mod_cast fin

/-- A uniformly sampled s-set has probability at most u^(-8) of passing.
The denominator is the actual, nonempty uniform layer. -/
theorem eventually_probability (k : ℕ) (hk : 2≤k) : ∀ᶠ u : ℕ in atTop,
    ∀ (K : Finset (Finset (Fin (u^(k+12))))) (N : Finset (Fin (u^(k+12))) → Finset (Fin (u^(k+12)))),
      (∀ P∈K, P.card≤k-1 ∧ (N P).card≤k ∧ Disjoint P (N P)) →
      (level (V:=Fin (u^(k+12))) k).card ≤ 24*((level k).filter (fun e => ¬avoids K e)).card →
      0 < (level (V:=Fin (u^(k+12))) (k*u)).card ∧
      (((level (k*u)).filter (survives K N)).card:ℝ) /
        ((level (V:=Fin (u^(k+12))) (k*u)).card:ℝ) ≤ 1/(u:ℝ)^8 := by
  filter_upwards [eventually_thin k hk, eventually_ge_atTop k] with u thin large
  have up : 0<u := by omega
  have sh : k*u≤u^(k+12) := calc
    _ ≤ u*u := Nat.mul_le_mul_right _ large
    _ = u^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_right up (by omega)
  have cardL : (level (V:=Fin (u^(k+12))) (k*u)).card=(u^(k+12)).choose (k*u) := by simp [level]
  have pos : 0<(level (V:=Fin (u^(k+12))) (k*u)).card := cardL ▸ Nat.choose_pos sh
  intro K N width messy
  refine ⟨pos,?_⟩
  apply (div_le_div_iff₀ (by exact_mod_cast pos) (by positivity)).mpr
  rw [one_mul]
  have h := (Nat.le_div_iff_mul_le (pow_pos up 8)).mp (thin K N width messy)
  rw [cardL]
  exact_mod_cast h

end FixedWidthKernel.Thin
