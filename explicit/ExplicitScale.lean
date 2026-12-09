import ExplicitWindow
import KScaleRate
import Mathlib.NumberTheory.Bertrand

/-! Deterministic prime choice p > u^k, explicit k-dependent scaling, and
quantitative interpolation without auxiliary exponent padding. -/
namespace ExplicitCNF.Scale
open Filter

/-- Natural block height scale h_0(k, u) = u^(k+1) matching the prime bound p > u^k. -/
abbrev blockHeight (k u : ℕ) : ℕ := u^(k+1)
abbrev blockBudget (k u : ℕ) : ℕ := densityBudget (blockHeight k u) k

/-- The binomial budget has no downward rounding jumps as the height increases. -/
theorem budget_mono {a b k : ℕ} (ha : 0<a) (hk : 0<k) (ab : a≤b) :
    densityBudget a k ≤ densityBudget b k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ha.trans_le ab).ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let c := densityBudget (a+1) (k+1)
  have low : c*(4*(a+1)) ≤ (a+1).choose (k+1) := Nat.div_mul_le_self ..
  have low' := Nat.mul_le_mul_right (k+1) low
  rw [← Nat.add_one_mul_choose_eq] at low'
  have lo' : (a+1)*(c*4*(k+1)) ≤ (a+1)*a.choose k := by
    convert low' using 1; ring
  have lo := Nat.le_of_mul_le_mul_left lo' (by omega)
  have hi := lo.trans (Nat.choose_le_choose k (by omega : a≤b))
  have hi' := Nat.mul_le_mul_left (b+1) hi
  rw [Nat.add_one_mul_choose_eq] at hi'
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  apply Nat.le_of_mul_le_mul_right (c:=k+1) _ (by omega)
  change c*(4*(b+1))*(k+1) ≤ _
  convert hi' using 1; ring

/-- The least prime strictly larger than u^k. -/
def fieldPrime (k u : ℕ) : ℕ := Nat.find
  (Nat.exists_infinite_primes (u^k+1))

theorem prime_spec (k u : ℕ) (hu : 0<u) :
    (fieldPrime k u).Prime ∧ u^k < fieldPrime k u ∧ fieldPrime k u ≤ 2*u^k := by
  obtain ⟨q,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (u^k) (by positivity)
  have h := Nat.find_spec (Nat.exists_infinite_primes (u^k+1))
  exact ⟨h.2, h.1, (Nat.find_min' _ ⟨lo,prime⟩).trans hi⟩

theorem prime_height (k u : ℕ) (hu : 0<u) :
    blockHeight k u ≤ u*fieldPrime k u ∧
    u*fieldPrime k u ≤ 2*blockHeight k u := by
  obtain ⟨_,l,h⟩ := prime_spec k u hu
  change u^(k+1) ≤ _ ∧ _ ≤ 2*u^(k+1)
  rw [pow_succ]; constructor
  · simpa [mul_comm] using Nat.mul_le_mul_left u l.le
  · simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left u h

def numerator (d : ℕ) := 3*(48*(d+2)*(d+1)+2*(d+2))
theorem fraction_eq (d u : ℕ) : rateFraction d u = (numerator d:ℝ)/u := by
  simp only [rateFraction,numerator,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]

/-- Concrete finite side conditions all follow from one cutoff in the column count u. -/
theorem parameters (d u : ℕ) (hu : 0<u) (a : d+2≤u)
    (b : 48*(d+2)*(d+1)^2 ≤ u) (l : numerator d ≤ u) :
    let p := fieldPrime (d+2) u
    p.Prime ∧ u≤p ∧ d+2≤u ∧ 48*(d+2)*(d+1)^2≤u ∧ u^(d+2)≤p ∧ numerator d≤u := by
  dsimp only
  obtain ⟨prime,lo,_⟩ := prime_spec (d+2) u hu
  have lu := Nat.pow_le_pow_right hu (show 1≤d+2 by omega)
  exact ⟨prime,(by simpa using lu.trans lo.le),a,b,lo.le,l⟩

/-- Elementary bound k! ≤ k^(k-1) for all k ≥ 2, avoiding any 2^k factor. -/
private theorem factorial_le_pow (k : ℕ) (hk : 2≤k) : k.factorial ≤ k^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have sub : m + 1 - 1 = m := by omega
    have pow_eq : (m + 1) ^ m = (m + 1) * (m + 1) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [sub, Nat.factorial_succ, pow_eq]
    apply Nat.mul_le_mul_left (m+1)
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) _)

/-- For h ≥ 2k^2, Bernoulli's inequality gives C(h,k) ≥ h^k / (2 k!). -/
private theorem choose_sharp (h k : ℕ) (hk : 2≤k) (hlarge : 2*k^2 ≤ h) :
    h^k ≤ (2*k.factorial)*h.choose k := by
  have hpos : (0:ℝ) < h := by
    have : 0 < h := by nlinarith
    exact_mod_cast this
  have low := Nat.pow_le_choose (α:=ℚ) k h
  have nat : (h+1-k)^k ≤ h.choose k * k.factorial := by
    have := (div_le_iff₀ (by positivity : (0:ℚ)<k.factorial)).mp low
    exact_mod_cast this
  have hge : k ≤ h := by nlinarith
  have mon : (h - k)^k ≤ (h + 1 - k)^k := Nat.pow_le_pow_left (by omega) k
  have bern : (1:ℝ)/2 ≤ (1 - (k:ℝ)/h)^k := by
    have h1 : (-2:ℝ) ≤ -(k:ℝ)/h := by
      have hk1 : (k:ℝ)/h ≤ 1 := (div_le_one hpos).2 (by exact_mod_cast hge)
      rw [neg_div]; linarith
    have b := one_add_mul_le_pow h1 k
    have h2 : (k:ℝ)^2 / h ≤ 1/2 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ)<2)]
      have : (2*k^2 : ℕ) ≤ h := hlarge
      have hr : 2*(k:ℝ)^2 ≤ (h:ℝ) := by exact_mod_cast this
      linarith
    have eq1 : 1 + (k:ℝ)*(-(k:ℝ)/h) = 1 - (k:ℝ)^2/h := by ring
    have eq2 : 1 + (-(k:ℝ)/h) = 1 - (k:ℝ)/h := by ring
    rw [eq1, eq2] at b
    linarith
  have sub_eq : 1 - (k:ℝ)/h = ((h - k : ℕ):ℝ)/h := by
    rw [Nat.cast_sub hge]
    field_simp [hpos.ne']
  rw [sub_eq, div_pow] at bern
  have hk_real : (h:ℝ)^k ≤ 2 * (((h - k : ℕ):ℝ)^k) := by
    have := (le_div_iff₀ (pow_pos hpos k)).1 bern
    linarith
  have hk_nat : h^k ≤ 2 * (h - k)^k := by exact_mod_cast hk_real
  calc
    h^k ≤ 2 * (h - k)^k := hk_nat
    _ ≤ 2 * (h + 1 - k)^k := Nat.mul_le_mul_left 2 mon
    _ ≤ 2 * (h.choose k * k.factorial) := Nat.mul_le_mul_left 2 nat
    _ = (2 * k.factorial) * h.choose k := by ring

private theorem budget_of_sharp (k h c : ℕ) (hk : 2≤k) (hh : 0<h) (hlarge : 2*k^2 ≤ h)
    (scale : (8*k.factorial)*c ≤ h^(k-1)) : c ≤ densityBudget h k := by
  unfold densityBudget
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  have pos : 0 < 2*k.factorial := by positivity
  apply Nat.le_of_mul_le_mul_left (c := 2*k.factorial) _ pos
  calc
    (2*k.factorial)*(c*(4*h)) = ((8*k.factorial)*c)*h := by ring
    _ ≤ h^(k-1)*h := Nat.mul_le_mul_right h scale
    _ = h^k := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1≤k)]
    _ ≤ (2*k.factorial)*h.choose k := choose_sharp h k hk hlarge

/-- Tight explicit interpolation using h_0(k, u) = u^(k+1). The height prefactor
32*k and logarithm prefactor 1/((k+1)*(k-1)) are both fully explicit in k. -/
theorem explicit_interpolation (k : ℕ) (hk : 2≤k) :
    ∀ m : ℕ, ∀ᶠ C : ℝ in atTop,
      ∃ u : ℕ, m≤u ∧ 0<u ∧ C ≤ (blockBudget k u : ℝ) ∧
        (blockHeight k u : ℝ) ≤ 32*(k:ℝ)*C^(1/((k-1:ℕ):ℝ)) ∧
        Real.log C / (((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ)) ≤ Real.log (u:ℝ) := by
  let a := k+1
  let e := k-1
  let d := a*e
  let A : ℕ := 16*k.factorial
  have ap : 0<a := by dsimp [a]; omega
  have ep : 0<e := by dsimp [e]; omega
  have dp : 0<d := Nat.mul_pos ap ep
  have AP : 0<A := by dsimp [A]; positivity
  have ad : 0<(a:ℝ) := by exact_mod_cast ap
  have ed : 0<(e:ℝ) := by exact_mod_cast ep
  have dd : 0<(d:ℝ) := by exact_mod_cast dp
  have AA : 1≤(A:ℝ) := by exact_mod_cast AP
  intro m
  let l := m + 2*k^2 + 2*a + 4
  filter_upwards [eventually_ge_atTop ((l:ℝ)^d), eventually_ge_atTop (1:ℝ)] with C big C1
  let x : ℝ := ((A:ℝ)*C)^(1/(d:ℝ))
  let u := ⌈x⌉₊
  have C0 : 0<C := by linarith
  have AC : 1≤(A:ℝ)*C := one_le_mul_of_one_le_of_one_le AA C1
  have x1 : 1≤x := Real.one_le_rpow AC (by positivity)
  have xu : x≤(u:ℝ) := Nat.le_ceil _
  have xd : x^d = (A:ℝ)*C := by
    dsimp [x]
    rw [←Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ dd.ne', Real.rpow_one]
  have cA : C≤(A:ℝ)*C := by nlinarith only [mul_le_mul_of_nonneg_right AA C0.le]
  have lx : (l:ℝ)≤x := by
    by_contra! hx
    have low : x^d < (l:ℝ)^d := pow_lt_pow_left₀ hx (by linarith) dp.ne'
    linarith [xd]
  have lu : l≤u := by exact_mod_cast lx.trans xu
  have mu : m≤u := by dsimp [l] at lu; omega
  have up : 0<u := by dsimp [l] at lu; omega
  have u2a : 2*a ≤ u := by dsimp [l] at lu; omega
  have u2k2 : 2*k^2 ≤ u := by dsimp [l] at lu; omega
  have uh : u ≤ blockHeight k u := by
    simpa only [blockHeight, pow_one] using Nat.pow_le_pow_right up (show 1≤k+1 by omega)
  have hh : 0 < blockHeight k u := lt_of_lt_of_le up uh
  have ule : (A:ℝ)*C ≤ (u:ℝ)^d := xd ▸ pow_le_pow_left₀ (by linarith) xu d
  have ceil : (⌈C⌉₊:ℝ) ≤ 2*C := (Nat.ceil_lt_add_one C0.le).le.trans (by linarith)
  have scale : (8*k.factorial)*⌈C⌉₊ ≤ (blockHeight k u)^(k-1) := by
    have h : ((8*k.factorial:ℕ):ℝ)*(⌈C⌉₊:ℝ) ≤ (u:ℝ)^d := by
      have := mul_le_mul_of_nonneg_left ceil (by positivity : (0:ℝ) ≤ ((8*k.factorial:ℕ):ℝ))
      have eqa : (A:ℝ) = 2*((8*k.factorial:ℕ):ℝ) := by dsimp [A]; push_cast; ring
      rw [eqa] at ule
      linarith only [this, ule]
    rw [show (blockHeight k u)^(k-1) = u^d by rw [blockHeight, ←pow_mul]]
    exact_mod_cast h
  have bud : C ≤ (blockBudget k u : ℝ) :=
    (Nat.le_ceil C).trans (by exact_mod_cast budget_of_sharp k (blockHeight k u) ⌈C⌉₊ hk hh (u2k2.trans uh) scale)
  have height_est : (blockHeight k u : ℝ) ≤ 32*(k:ℝ)*C^(1/(e:ℝ)) := by
    have ur : (0:ℝ) < u := by exact_mod_cast up
    have ux1 : (u:ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith : (0:ℝ)≤x)).le
    have xdiv : 1 - 1/(2*(a:ℝ)) ≤ x/(u:ℝ) := by
      have h2a : (2*(a:ℝ)) ≤ (u:ℝ) := by exact_mod_cast u2a
      have hinv : 1/(u:ℝ) ≤ 1/(2*(a:ℝ)) := one_div_le_one_div_of_le (by positivity) h2a
      have hxu : 1 - 1/(u:ℝ) ≤ x/(u:ℝ) := by
        rw [sub_le_iff_le_add, ←add_div, le_div_iff₀ ur]
        linarith
      linarith
    have ha1 : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ap
    have hhalf : 1/(2*(a:ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have bern : (1:ℝ)/2 ≤ (x/(u:ℝ))^a := by
      have h1 : (-2:ℝ) ≤ -1/(2*(a:ℝ)) := by rw [neg_div]; linarith
      have b := one_add_mul_le_pow h1 a
      have eq1 : 1 + (a:ℝ)*(-1/(2*(a:ℝ))) = 1/2 := by field_simp [ad.ne']; ring
      have eq2 : 1 + (-1/(2*(a:ℝ))) = 1 - 1/(2*(a:ℝ)) := by ring
      rw [eq1, eq2] at b
      exact b.trans (pow_le_pow_left₀ (by linarith) xdiv a)
    rw [div_pow] at bern
    have ua_le : (u:ℝ)^a ≤ 2*x^a := by
      have := (le_div_iff₀ (pow_pos ur a)).1 bern
      linarith
    have xa : x^a = ((A:ℝ)*C)^(1/(e:ℝ)) := by
      dsimp [x]
      rw [←Real.rpow_mul_natCast (by positivity)]
      congr 1
      dsimp [d]; push_cast; field_simp
    have A_le : (A:ℝ) ≤ (16*(k:ℝ))^e := by
      have f_le : k.factorial ≤ k^e := factorial_le_pow k hk
      have s16 : 16 ≤ 16^e := by
        simpa only [pow_one] using Nat.pow_le_pow_right (show 1≤16 by norm_num) ep
      have nat_le : A ≤ (16*k)^e := by
        rw [mul_pow]
        exact Nat.mul_le_mul s16 f_le
      exact_mod_cast nat_le
    have A_rpow : (A:ℝ)^(1/(e:ℝ)) ≤ 16*(k:ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) A_le (by positivity : (0:ℝ) ≤ 1/(e:ℝ))
      rw [←Real.rpow_natCast (16*(k:ℝ)), ←Real.rpow_mul (by positivity),
          mul_one_div_cancel ed.ne', Real.rpow_one] at h
      exact h
    change ((u^a:ℕ):ℝ) ≤ 32*(k:ℝ)*C^(1/(e:ℝ))
    push_cast
    calc
      (u:ℝ)^a ≤ 2*x^a := ua_le
      _ = 2*((A:ℝ)^(1/(e:ℝ))*C^(1/(e:ℝ))) := by rw [xa, Real.mul_rpow (by positivity) C0.le]
      _ ≤ 2*((16*(k:ℝ))*C^(1/(e:ℝ))) := by gcongr
      _ = 32*(k:ℝ)*C^(1/(e:ℝ)) := by ring
  have log_est : Real.log C / (((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ)) ≤ Real.log (u:ℝ) := by
    have a1 := Real.log_le_log C0 (cA.trans ule)
    rw [Real.log_pow] at a1
    have deq : (d:ℝ) = ((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ) := by dsimp [d,a,e]; push_cast; ring
    rw [←deq]
    exact (div_le_iff₀ dd).2 (by linarith)
  exact ⟨u, mu, up, bud, height_est, log_est⟩

/-- Once u ≥ (numerator d)^2, dividing by numerator d loses at most half the logarithm. -/
theorem log_div_numerator (d u : ℕ) (hu : 0<u) (big : (numerator d)^2 ≤ u) :
    Real.log (u:ℝ) ≤ 2*Real.log ((u:ℝ)/numerator d) := by
  have A0 : 0 < numerator d := by unfold numerator; positivity
  have ar : (0:ℝ) < numerator d := by exact_mod_cast A0
  have ur : (0:ℝ) < u := by exact_mod_cast hu
  have sq : (u:ℝ) ≤ ((u:ℝ)/numerator d)^2 := by
    have b : (numerator d:ℝ)^2 ≤ u := by exact_mod_cast big
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left b ur.le]
  have a2 := Real.log_le_log ur sq
  rwa [Real.log_pow] at a2

/-- Explicit universal rate coefficient c_k = 1 / (3072 * k^2 * (k+1) * (k-1)). -/
noncomputable def explicitRateConst (k : ℕ) : ℝ :=
  1 / (3072 * (k:ℝ)^2 * ((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ))

theorem explicitRateConst_pos {k : ℕ} (hk : 2≤k) : 0 < explicitRateConst k := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ep : 0 < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0<k-1 by omega)
  have ap : 0 < ((k+1:ℕ):ℝ) := by positivity
  unfold explicitRateConst
  positivity

/-- For every sufficiently large real density, the explicit prime block p > s^k
attains the signed single-piece exponential bound with explicit coefficient c_k. -/
theorem real_scale (d : ℕ) :
    let k := d+2
    ∀ m : ℕ, ∀ᶠ C : ℝ in atTop,
      ∃ u : ℕ, m≤u ∧ 0<u ∧ d+2≤u ∧ 48*(d+2)*(d+1)^2≤u ∧ numerator d≤u ∧
        let h := u*fieldPrime k u
        C ≤ (densityBudget h k : ℝ) ∧
        ∀ t : ℕ, (rateFraction d u)^((t:ℝ)/(24*(k:ℝ))) ≤
          Real.exp (-(explicitRateConst k * (t*(h:ℝ)) * Real.log C / C^(1/((d+1:ℕ):ℝ)))) := by
  dsimp only
  let k := d+2
  have hk : 2≤k := by dsimp [k]; omega
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ap : 0 < ((k+1:ℕ):ℝ) := by positivity
  have ep : 0 < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0<k-1 by omega)
  intro m
  let M := m + (d+2) + 48*(d+2)*(d+1)^2 + (numerator d)^2 + numerator d
  filter_upwards [explicit_interpolation k hk M, eventually_ge_atTop (1:ℝ)] with C pick C1
  obtain ⟨u, um, ur, bc, hb, lb⟩ := pick
  have big : (numerator d)^2 ≤ u := by dsimp [M] at um; omega
  obtain ⟨hlo, hhi⟩ := prime_height k u ur
  have mono := budget_mono (show 0 < blockHeight k u by exact pow_pos ur _) (show 0<k by omega) hlo
  have bC : C ≤ (densityBudget (u*fieldPrime k u) k : ℝ) := bc.trans (by exact_mod_cast mono)
  let X := C^(1/((d+1:ℕ):ℝ))
  have C0 : 0 < C := by linarith
  have xp : 0 < X := by dsimp [X]; positivity
  have he : k - 1 = d + 1 := rfl
  rw [he] at hb
  have hupp : ((u*fieldPrime k u:ℕ):ℝ) ≤ 64*(k:ℝ)*X := by
    have h1 : ((u*fieldPrime k u:ℕ):ℝ) ≤ 2*(blockHeight k u:ℝ) := by exact_mod_cast hhi
    linarith only [h1, hb]
  let v := (u:ℝ)/numerator d
  have n0 : 0 < numerator d := by unfold numerator; positivity
  have vp : 0 < v := by dsimp [v]; positivity
  have lv : Real.log C / (2*((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ)) ≤ Real.log v := by
    have l1 := lb.trans (log_div_numerator d u ur big)
    have : Real.log C / (2*((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ)) =
        (Real.log C / (((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ))) / 2 := by ring
    rw [this]
    linarith
  have logC := Real.log_nonneg C1
  have scaled : explicitRateConst k * ((u*fieldPrime k u:ℕ):ℝ) * Real.log C / X ≤
      Real.log v / (24*(k:ℝ)) := by
    apply (div_le_div_iff₀ xp (by positivity : (0:ℝ) < 24*(k:ℝ))).2
    have eqc : explicitRateConst k * (24*(k:ℝ)) * (64*(k:ℝ)) =
        1 / (2*((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ)) := by
      unfold explicitRateConst
      field_simp [kp.ne', ap.ne', ep.ne']
      ring
    calc
      explicitRateConst k * ((u*fieldPrime k u:ℕ):ℝ) * Real.log C * (24*(k:ℝ))
          = (explicitRateConst k * (24*(k:ℝ))) * ((u*fieldPrime k u:ℕ):ℝ) * Real.log C := by ring
      _ ≤ (explicitRateConst k * (24*(k:ℝ))) * (64*(k:ℝ)*X) * Real.log C := by
          have := explicitRateConst_pos hk
          gcongr
      _ = (explicitRateConst k * (24*(k:ℝ)) * (64*(k:ℝ))) * Real.log C * X := by ring
      _ = (Real.log C / (2*((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ))) * X := by rw [eqc]; ring
      _ ≤ Real.log v * X := mul_le_mul_of_nonneg_right lv xp.le
  refine ⟨u, by dsimp [M] at um; omega, ur, by dsimp [M] at um; omega,
    by dsimp [M] at um; omega, by dsimp [M] at um; omega, bC, ?_⟩
  intro t
  have inv : rateFraction d u = v⁻¹ := by rw [fraction_eq]; dsimp [v]; rw [inv_div]
  change (rateFraction d u)^((t:ℝ)/(24*(k:ℝ))) ≤
    Real.exp (-(explicitRateConst k * (t*((u*fieldPrime k u:ℕ):ℝ)) * Real.log C / X))
  rw [inv, Real.rpow_def_of_pos (inv_pos.mpr vp), Real.log_inv]
  apply Real.exp_le_exp.mpr
  have ls := mul_le_mul_of_nonneg_left scaled (Nat.cast_nonneg t)
  calc
    -Real.log v * ((t:ℝ)/(24*(k:ℝ))) = -((t:ℝ) * (Real.log v / (24*(k:ℝ)))) := by ring
    _ ≤ -((t:ℝ) * (explicitRateConst k * ((u*fieldPrime k u:ℕ):ℝ) * Real.log C / X)) := by linarith
    _ = -(explicitRateConst k * (t*((u*fieldPrime k u:ℕ):ℝ)) * Real.log C / X) := by ring

/-- Explicit inversion from discrete prime-block rates to the base-two bound
C ≥ (log_2(1/ε) / (3072 * k^2 * (k+1) * ε))^(k-1). -/
theorem explicit_from_discrete (d : ℕ) (P : ℝ → ℝ → Prop)
    (rate : ∀ᶠ u : ℕ in atTop, ∀ C ε : ℝ, 0<ε →
      C ≤ (densityBudget (u * fieldPrime (d+2) u) (d+2) : ℝ) → P C ε →
      Real.logb 2 ((u:ℝ) / numerator d) ≤ 24*((d+2:ℕ):ℝ)*ε*((u * fieldPrime (d+2) u : ℕ):ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ → P C ε →
      (Real.logb 2 (1/ε) / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * ε))^(d+1) ≤ C := by
  let k := d+2
  have hk : 2≤k := by dsimp [k]; omega
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ap : 0 < ((k+1:ℕ):ℝ) := by positivity
  have ep : 0 < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0<k-1 by omega)
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp rate
  let M := max m ((numerator d)^2 + 2)
  obtain ⟨low, hlow⟩ := eventually_atTop.mp (explicit_interpolation k hk M)
  let c : ℝ := 1 / (3072 * Real.log 2 * (k:ℝ)^2 * ((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ))
  have c0 : 0 < c := by dsimp [c]; positivity
  let cutoff := max low (Real.exp (1/c))
  have above := le_max_right low (Real.exp (1/c))
  have cut0 : 0 < cutoff := (Real.exp_pos _).trans_le above
  have lc := Real.log_le_log (Real.exp_pos _) above
  rw [Real.log_exp] at lc
  have large : 1 ≤ c * Real.log cutoff := by
    have := (div_le_iff₀ c0).mp lc
    linarith only [this]
  have cutlog : 0 < Real.log cutoff := (by positivity : 0 < 1/c).trans_le lc
  obtain ⟨u0, mu0, u0p, bu0, _h0, lg0⟩ := hlow cutoff (le_max_left ..)
  have u0big : (numerator d)^2 ≤ u0 := by
    have : (numerator d)^2 + 2 ≤ M := le_max_right ..
    omega
  have u0m : m ≤ u0 := (le_max_left ..).trans mu0
  obtain ⟨h0lo, _⟩ := prime_height k u0 u0p
  have bu0' : cutoff ≤ (densityBudget (u0 * fieldPrime k u0) k : ℝ) :=
    bu0.trans (by exact_mod_cast budget_mono (pow_pos u0p _) (by omega) h0lo)
  have h0pos : 0 < ((u0 * fieldPrime k u0 : ℕ):ℝ) := by
    have : 0 < u0 * fieldPrime k u0 := Nat.mul_pos u0p (prime_spec k u0 u0p).1.pos
    exact_mod_cast this
  let num0 := Real.log cutoff / (2 * ((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ))
  have num0pos : 0 < num0 := by dsimp [num0]; positivity
  let entry := num0 / (48 * (k:ℝ) * Real.log 2 * ((u0 * fieldPrime k u0 : ℕ):ℝ))
  have entry0 : 0 < entry := by dsimp [entry]; positivity
  refine ⟨min 1 entry, lt_min (by norm_num) entry0, ?_⟩
  intro C ε he he0 enough
  have small : ε ≤ entry := he0.trans (min_le_right ..)
  have he1 : ε ≤ 1 := he0.trans (min_le_left ..)
  have cutC : cutoff ≤ C := by
    by_contra! hh
    have ru := hm u0 u0m C ε he (hh.le.trans bu0') enough
    rw [Real.logb] at ru
    have ru_ln : Real.log ((u0:ℝ) / numerator d) ≤
        24 * (k:ℝ) * Real.log 2 * ε * ((u0 * fieldPrime k u0 : ℕ):ℝ) := by
      have := (div_le_iff₀ log2).mp ru
      linarith
    have l0 : num0 ≤ Real.log ((u0:ℝ) / numerator d) := by
      have := lg0.trans (log_div_numerator d u0 u0p u0big)
      have eq0 : num0 = (Real.log cutoff / (((k+1:ℕ):ℝ)*((k-1:ℕ):ℝ))) / 2 := by dsimp [num0]; ring
      rw [eq0]; linarith
    have rc := (le_div_iff₀ (show 0 < 48*(k:ℝ)*Real.log 2*((u0*fieldPrime k u0:ℕ):ℝ) by positivity)).mp small
    nlinarith only [l0, ru_ln, rc, num0pos]
  have C0 : 0 < C := cut0.trans_le cutC
  have loglarge : 1 ≤ c * Real.log C := large.trans (mul_le_mul_of_nonneg_left (Real.log_le_log cut0 cutC) c0.le)
  obtain ⟨u, mu, up, bu, hbound, lbound⟩ := hlow C ((le_max_left ..).trans cutC)
  have ubig : (numerator d)^2 ≤ u := by
    have : (numerator d)^2 + 2 ≤ M := le_max_right ..
    omega
  have um : m ≤ u := (le_max_left ..).trans mu
  obtain ⟨hlo, hhi⟩ := prime_height k u up
  have bu' : C ≤ (densityBudget (u * fieldPrime k u) k : ℝ) :=
    bu.trans (by exact_mod_cast budget_mono (pow_pos up _) (by omega) hlo)
  have ru := hm u um C ε he bu' enough
  rw [Real.logb] at ru
  have ru_ln : Real.log ((u:ℝ) / numerator d) ≤
      24 * (k:ℝ) * Real.log 2 * ε * ((u * fieldPrime k u : ℕ):ℝ) := by
    have := (div_le_iff₀ log2).mp ru
    linarith
  have lhalf : Real.log C / (2 * ((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ)) ≤ Real.log ((u:ℝ) / numerator d) := by
    have := lbound.trans (log_div_numerator d u up ubig)
    have : Real.log C / (2 * ((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ)) =
        (Real.log C / (((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ))) / 2 := by ring
    rw [this]; linarith
  have hupp : ((u * fieldPrime k u : ℕ):ℝ) ≤ 64 * (k:ℝ) * C^(1/((k-1:ℕ):ℝ)) := by
    have h1 : ((u * fieldPrime k u : ℕ):ℝ) ≤ 2 * (blockHeight k u : ℝ) := by exact_mod_cast hhi
    linarith only [h1, hbound]
  have rateC : c * Real.log C ≤ ε * C^(1/((k-1:ℕ):ℝ)) := by
    have hmul : 24*(k:ℝ)*Real.log 2*ε*((u*fieldPrime k u:ℕ):ℝ) ≤
        1536 * Real.log 2 * (k:ℝ)^2 * ε * C^(1/((k-1:ℕ):ℝ)) := by
      have := mul_le_mul_of_nonneg_left hupp (show 0 ≤ 24*(k:ℝ)*Real.log 2*ε by positivity)
      linarith only [this]
    have comb : Real.log C / (2 * ((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ)) ≤
        1536 * Real.log 2 * (k:ℝ)^2 * ε * C^(1/((k-1:ℕ):ℝ)) := lhalf.trans (ru_ln.trans hmul)
    have den : 0 < 1536 * Real.log 2 * (k:ℝ)^2 := by positivity
    have divd := (div_le_iff₀ den).2 (by linarith only [comb] :
        Real.log C / (2 * ((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ)) ≤
        (ε * C^(1/((k-1:ℕ):ℝ))) * (1536 * Real.log 2 * (k:ℝ)^2))
    have hring : c * Real.log C =
        (Real.log C / (2 * ((k+1:ℕ):ℝ) * ((k-1:ℕ):ℝ))) / (1536 * Real.log 2 * (k:ℝ)^2) := by
      dsimp [c]
      field_simp [den.ne', ap.ne', ep.ne']
      ring
    rw [hring]
    exact divd
  have inv := FixedWidthKernel.Scale.invert_rate (d+1) (by omega) c C ε c0 C0 he he1 loglarge rateC
  have eq_base : (c * ((d+1:ℕ):ℝ)) * (Real.log (1/ε) / ε) =
      Real.logb 2 (1/ε) / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * ε) := by
    rw [Real.logb]
    dsimp [c, k]
    have hd1 : (0:ℝ) < ((d+1:ℕ):ℝ) := by positivity
    have hd2 : (0:ℝ) < ((d+2:ℕ):ℝ) := by positivity
    have hd3 : (0:ℝ) < ((d+3:ℕ):ℝ) := by positivity
    have haq : ((d+2+1:ℕ):ℝ) = ((d+3:ℕ):ℝ) := by norm_cast
    rw [haq]
    field_simp [log2.ne', hd1.ne', hd2.ne', hd3.ne', he.ne']
  rw [←mul_pow, eq_base] at inv
  exact inv

#print axioms real_scale
#print axioms explicit_from_discrete
end ExplicitCNF.Scale
