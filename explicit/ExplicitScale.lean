import ExplicitWindow
import KScalePiece
import Mathlib.NumberTheory.Bertrand

/-! Deterministic prime choice, integer budgets, and quantitative interpolation. -/
namespace ExplicitCNF.Scale
open Filter
open FixedWidthKernel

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

/-- A canonical prime. Searching the integers in the displayed interval finds it. -/
def fieldPrime (k u : ℕ) : ℕ := Nat.find
  (Nat.exists_infinite_primes (u^(k+11)+1))
theorem prime_spec (k u : ℕ) (hu : 0<u) :
    (fieldPrime k u).Prime ∧ u^(k+11) < fieldPrime k u ∧ fieldPrime k u ≤ 2*u^(k+11) := by
  obtain ⟨q,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (u^(k+11)) (by positivity)
  have h := Nat.find_spec (Nat.exists_infinite_primes (u^(k+11)+1))
  exact ⟨h.2,h.1, (Nat.find_min' _ ⟨lo,prime⟩).trans hi⟩

theorem prime_height (k u : ℕ) (hu : 0<u) :
    FixedWidthKernel.Scale.height k u ≤ u*fieldPrime k u ∧
    u*fieldPrime k u ≤ 2*FixedWidthKernel.Scale.height k u := by
  obtain ⟨_,l,h⟩ := prime_spec k u hu
  change u^(k+11+1) ≤ _ ∧ _ ≤ 2*u^(k+11+1)
  rw [pow_succ]; constructor
  · simpa [mul_comm] using Nat.mul_le_mul_left u l.le
  · simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left u h

def numerator (d : ℕ) := 3*(48*(d+2)*(d+1)+2*(d+2))
theorem fraction_eq (d u : ℕ) : rateFraction d u = (numerator d:ℝ)/u := by
  simp only [rateFraction,numerator,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]

/-- Concrete finite side conditions all follow from one cutoff in the scale u. -/
theorem parameters (d u : ℕ) (hu : 0<u) (a : d+2≤u)
    (b : 48*(d+2)*(d+1)^2 ≤ u) (l : numerator d ≤u) :
    let p := fieldPrime (d+2) u
    p.Prime ∧ u≤p ∧ d+2≤u ∧ 48*(d+2)*(d+1)^2≤u ∧ u^(d+2)≤p ∧ numerator d≤u := by
  dsimp only
  obtain ⟨prime,lo,_⟩ := prime_spec (d+2) u hu
  have pu := Nat.pow_le_pow_right hu (show d+2≤d+2+11 by omega)
  have lu := Nat.pow_le_pow_right hu (show 1≤d+2+11 by omega)
  exact ⟨prime,(by simpa using lu.trans lo.le),a,b,pu.trans lo.le,l⟩

/-- The positive numerator in the sampling loss only halves the logarithmic
gain once the scale exceeds its square. -/
theorem log_numerator (d u : ℕ) (hu : 0<u) (big : (numerator d)^2≤u) :
    Real.log ((((d+2-1:ℕ):ℝ)*u)/(d+2:ℕ)) ≤ 2*Real.log ((u:ℝ)/numerator d) := by
  have A0 : 0<numerator d := by unfold numerator; positivity
  have ar : (0:ℝ)<numerator d := by exact_mod_cast A0
  have ur : (0:ℝ)<u := by exact_mod_cast hu
  have lr : (0:ℝ)<((d+2-1:ℕ):ℝ)*u/(d+2:ℕ) := by
    apply div_pos (mul_pos (by exact_mod_cast (show 0<d+2-1 by omega)) ur) (by positivity)
  have le : (((d+2-1:ℕ):ℝ)*u)/(d+2:ℕ) ≤ (u:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm (u:ℝ)]
    gcongr;omega
  have sq : (u:ℝ) ≤ ((u:ℝ)/numerator d)^2 := by
    have b : (numerator d:ℝ)^2≤u := by exact_mod_cast big
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left b ur.le]
  calc _ ≤ Real.log (((u:ℝ)/numerator d)^2) := Real.log_le_log lr (le.trans sq)
       _ = _ := by rw [Real.log_pow]; norm_num

/-- For every sufficiently large real density, the explicit prime block has
the expected signed single-piece loss at all repetition counts simultaneously. -/
theorem real_scale (d : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ m : ℕ, ∀ᶠ C : ℝ in atTop,
      ∃ u : ℕ, m≤u ∧ 0<u ∧ d+2≤u ∧ 48*(d+2)*(d+1)^2≤u ∧ numerator d≤u ∧
        let h := u*fieldPrime (d+2) u
        C≤(densityBudget h (d+2):ℝ) ∧
        ∀ t : ℕ, (rateFraction d u)^((t:ℝ)/(24*(d+2:ℕ))) ≤
          Real.exp (-(c*(t*(h:ℝ))*Real.log C / C^(1/((d+1:ℕ):ℝ)))) := by
  let k := d+2
  obtain ⟨B,b,B0,b0,interp⟩ := FixedWidthKernel.Scale.interpolation k (by dsimp [k];omega)
  have k0 : 0<(k:ℝ) := by dsimp [k];positivity
  let c := b/(4*B*(24*(k:ℝ)))
  have cp : 0<c := by dsimp [c]; positivity
  refine ⟨c,cp,?_⟩
  intro m
  let M := m+(d+2)+48*(d+2)*(d+1)^2+(numerator d)^2+numerator d
  filter_upwards [interp M,eventually_ge_atTop (1:ℝ)] with C pick C1
  obtain ⟨u,um,bc,hb,lb⟩ := pick
  have big : (numerator d)^2≤u := by dsimp [M] at um;omega
  have ur : 0<u := by dsimp [M] at um;omega
  have up : (0:ℝ)<u := by exact_mod_cast ur
  have C0 : 0<C := by linarith
  let h := u*fieldPrime k u
  obtain ⟨hlo,hhi⟩:=prime_height k u ur
  have mono := budget_mono (show 0<FixedWidthKernel.Scale.height k u by exact pow_pos ur _) (show 0<k by dsimp [k];omega) hlo
  have bC : C≤(densityBudget h k:ℝ) := bc.trans (by exact_mod_cast mono)
  let X := C^(1/((d+1:ℕ):ℝ))
  have xp : 0<X := by dsimp [X];positivity
  have he : k-1 = d+1 := rfl
  rw [he] at hb
  change (FixedWidthKernel.Scale.height k u:ℝ) ≤ B*X at hb
  have hupp : (h:ℝ)≤2*(B*X) := by
    have h1 : (h:ℝ) ≤ 2*(FixedWidthKernel.Scale.height k u:ℝ) := by exact_mod_cast hhi
    linarith only [h1,hb]
  let v := (u:ℝ)/numerator d
  have n0 : 0<numerator d := by unfold numerator;positivity
  have n0r : (0:ℝ)<numerator d := by exact_mod_cast n0
  have vp : 0<v := by dsimp [v];positivity
  have lv : b*Real.log C≤2*Real.log v := lb.trans (log_numerator d u ur big)
  have logC := Real.log_nonneg C1
  have scaled : c*(h:ℝ)*Real.log C / X ≤ Real.log v/(24*(k:ℝ)) := by
    apply (div_le_div_iff₀ xp (show 0<24*(k:ℝ) by positivity)).2
    have eq : c*(24*(k:ℝ))*(2*B)=b/2 := by dsimp [c];field_simp;ring
    calc
      _ = (c*(24*k))*(h:ℝ)*Real.log C := by ring
      _ ≤ (c*(24*k))*(2*(B*X))*Real.log C := by gcongr
      _ = (b/2)*Real.log C*X := by rw [←eq];ring
      _ ≤ Real.log v*X := mul_le_mul_of_nonneg_right (by linarith only [lv]) xp.le
  refine ⟨u,by dsimp [M] at um;omega,ur,by dsimp [M] at um;omega,by dsimp [M] at um;omega,by dsimp [M] at um;omega,bC,?_⟩
  intro t
  have inv : rateFraction d u=v⁻¹ := by rw [fraction_eq];dsimp [v];rw [inv_div]
  change (rateFraction d u)^((t:ℝ)/(24*(k:ℝ))) ≤ Real.exp (-(c*(t*(h:ℝ))*Real.log C / X))
  rw [inv,Real.rpow_def_of_pos (inv_pos.mpr vp),Real.log_inv]
  apply Real.exp_le_exp.mpr
  have ls := mul_le_mul_of_nonneg_left scaled (show 0≤(t:ℝ) by positivity)
  calc
    _ = -((t:ℝ)*(Real.log v/(24*k))) := by ring
    _ ≤ -((t:ℝ)*(c*(h:ℝ)*Real.log C/X)) := neg_le_neg ls
    _ = _ := by ring

#print axioms real_scale
end ExplicitCNF.Scale
