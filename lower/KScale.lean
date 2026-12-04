import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! Interpolation from the sampled integer density sequence to all large
real budgets. All constants may depend on the fixed width, but not on the
lower cutoff on the sample parameter. -/
namespace FixedWidthKernel.Scale
open Filter

abbrev height (k u : ℕ) := u^(k+12)
abbrev budget (k u : ℕ) := (height k u).choose k / (4*height k u)

private theorem choose_est (h k : ℕ) (large : 2*k≤h) :
    h^k ≤ (2^k*k.factorial)*h.choose k := by
  have low := Nat.pow_le_choose (α:=ℚ) k h
  have nat : (h+1-k)^k ≤ h.choose k*k.factorial := by
    have := (div_le_iff₀ (by positivity : (0:ℚ)<k.factorial)).mp low
    exact_mod_cast this
  have two : h ≤ 2*(h+1-k) := by omega
  calc
    h^k ≤ (2*(h+1-k))^k := Nat.pow_le_pow_left two k
    _ = 2^k*(h+1-k)^k := mul_pow ..
    _ ≤ 2^k*(h.choose k*k.factorial) := Nat.mul_le_mul_left _ nat
    _ = _ := by ring

private theorem budget_of_power (k h c : ℕ) (hk : 1≤k) (hh : 0<h) (large : 2*k≤h)
    (scale : (4*(2^k*k.factorial))*c ≤ h^(k-1)) : c ≤ h.choose k / (4*h) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  have pos : 0<2^k*k.factorial := by positivity
  apply Nat.le_of_mul_le_mul_left (c:=2^k*k.factorial) _ pos
  calc
    _ = ((4*(2^k*k.factorial))*c)*h := by ring
    _ ≤ h^(k-1)*h := Nat.mul_le_mul_right _ scale
    _ = h^k := by rw [←pow_succ, Nat.sub_add_cancel hk]
    _ ≤ _ := choose_est h k large

/-- For each fixed k there are constants B,b>0. Above any prescribed
integer cutoff m, every sufficiently large *real* budget C is dominated
by an integer sample budget, with simultaneous height and logarithm bounds. -/
theorem interpolation (k : ℕ) (hk : 2≤k) :
    ∃ B b : ℝ, 0<B ∧ 0<b ∧ ∀ m : ℕ, ∀ᶠ C : ℝ in atTop,
      ∃ u : ℕ, m≤u ∧ C≤(budget k u:ℝ) ∧
        (height k u:ℝ)≤B*C^(1/((k-1:ℕ):ℝ)) ∧
        b*Real.log C≤Real.log (((k-1:ℕ):ℝ)*u/k) := by
  let a := k+12
  let e := k-1
  let d := a*e
  let A : ℕ := 8*(2^k*k.factorial)
  have ap : 0<a := by dsimp [a];omega
  have ep : 0<e := by dsimp [e];omega
  have dp : 0<d := Nat.mul_pos ap ep
  have AP : 0<A := by dsimp [A];positivity
  have ad : 0<(a:ℝ) := by exact_mod_cast ap
  have ed : 0<(e:ℝ) := by exact_mod_cast ep
  have dd : 0<(d:ℝ) := by exact_mod_cast dp
  have AA : 1≤(A:ℝ) := by exact_mod_cast AP
  refine ⟨(2:ℝ)^a*(A:ℝ)^(1/(e:ℝ)),1/(2*(d:ℝ)),by positivity,by positivity,?_⟩
  intro m
  let l := m+2*k+4
  filter_upwards [eventually_ge_atTop ((l:ℝ)^d),eventually_ge_atTop (1:ℝ)] with C big C1
  let x : ℝ := ((A:ℝ)*C)^(1/(d:ℝ))
  let u := ⌈x⌉₊
  have C0 : 0<C := by linarith
  have AC : 1≤(A:ℝ)*C := one_le_mul_of_one_le_of_one_le AA C1
  have x1 : 1≤x := Real.one_le_rpow AC (by positivity)
  have xu : x≤(u:ℝ) := Nat.le_ceil _
  have ux : (u:ℝ)≤2*x := by
    have := Nat.ceil_lt_add_one (show 0≤x by linarith)
    change (u:ℝ)<x+1 at this
    linarith
  have xd : x^d=(A:ℝ)*C := by
    dsimp [x]
    rw [←Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ dd.ne',Real.rpow_one]
  have cA : C≤(A:ℝ)*C := by nlinarith only [mul_le_mul_of_nonneg_right AA C0.le]
  have lx : (l:ℝ)≤x := by
    by_contra! hx
    have low : x^d < (l:ℝ)^d := pow_lt_pow_left₀ hx (by linarith) dp.ne'
    linarith [xd]
  have lu : l≤u := by exact_mod_cast lx.trans xu
  have mu : m≤u := by dsimp [l] at lu;omega
  have ku : 2*k≤u := by dsimp [l] at lu;omega
  have u4 : 4≤u := by dsimp [l] at lu;omega
  have u1 : 1≤u := by omega
  have uh : u≤height k u := by simpa using (Nat.pow_le_pow_right u1 (show 1≤k+12 by omega))
  have hh : 0<height k u := lt_of_lt_of_le (by omega : 0<u) uh
  have ule : (A:ℝ)*C≤(u:ℝ)^d := xd ▸ pow_le_pow_left₀ (by linarith) xu d
  have ceil : (⌈C⌉₊:ℝ)≤2*C := (Nat.ceil_lt_add_one C0.le).le.trans (by linarith)
  let a0 : ℕ := 4*(2^k*k.factorial)
  have eqa : (A:ℝ)=2*(a0:ℝ) := by dsimp [A,a0];push_cast;ring
  have scale : a0*⌈C⌉₊≤height k u^(k-1) := by
    have h : (a0:ℝ)*(⌈C⌉₊:ℝ)≤(u:ℝ)^d := by
      have := mul_le_mul_of_nonneg_left ceil (show 0≤(a0:ℝ) by positivity)
      rw [eqa] at ule
      linarith only [this,ule]
    rw [show height k u^(k-1)=u^d by rw [height,←pow_mul]]
    exact_mod_cast h
  refine ⟨u,mu,(Nat.le_ceil C).trans (by exact_mod_cast budget_of_power k (height k u) ⌈C⌉₊ (by omega) hh (ku.trans uh) scale),?_,?_⟩
  · have xa : x^a=((A:ℝ)*C)^(1/(e:ℝ)) := by
      dsimp [x]
      rw [←Real.rpow_mul_natCast (by positivity)]
      congr 1
      dsimp [d];push_cast;field_simp
    change ((u^a:ℕ):ℝ) ≤ ((2:ℝ)^a*(A:ℝ)^(1/(e:ℝ)))*C^(1/(e:ℝ))
    push_cast
    calc
      _ ≤ (2*x)^a := pow_le_pow_left₀ (by positivity) ux a
      _ = _ := by rw [mul_pow,xa,Real.mul_rpow (by positivity) C0.le];ring
  · have v : (u:ℝ)/2≤(e:ℝ)*u/k := by
      apply (le_div_iff₀ (show 0<(k:ℝ) by exact_mod_cast (by omega : 0<k))).2
      have ke : (k:ℝ)≤2*(e:ℝ) := by exact_mod_cast (show k≤2*e by dsimp [e];omega)
      nlinarith only [mul_le_mul_of_nonneg_left ke (show 0≤(u:ℝ) by positivity)]
    have u4r : 4≤(u:ℝ) := by exact_mod_cast u4
    have plus : 0<(e:ℝ)*u/k := by linarith
    have sq : (u:ℝ)≤((e:ℝ)*u/k)^2 := by
      have v2 := pow_le_pow_left₀ (show 0≤(u:ℝ)/2 by positivity) v 2
      nlinarith only [v2,mul_le_mul_of_nonneg_right u4r (show 0≤(u:ℝ) by positivity)]
    have a1 := Real.log_le_log C0 (cA.trans ule)
    have a2 := Real.log_le_log (show 0<(u:ℝ) by linarith) sq
    rw [Real.log_pow] at a1 a2
    change 1/(2*(d:ℝ))*Real.log C≤Real.log ((e:ℝ)*u/k)
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [a1,mul_le_mul_of_nonneg_left a2 dd.le]

end FixedWidthKernel.Scale
