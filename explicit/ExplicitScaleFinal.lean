import ExplicitScale
import ExplicitEndpoint
import KScaleRate
import KSampleCover

/-! The all-real density statement uses the canonical finite-field blocks and
genuine assignments on the original Boolean variables. -/
namespace ExplicitCNF.Scale
open Finset Filter Phase3.StandardModel Phase9.LocalBarrier Phase9.MainBound ExactWidth.Prefix
open scoped Classical

instance canonicalPrimeFact (k u : ℕ) : Fact (fieldPrime k u).Prime :=
  ⟨(Nat.find_spec (Nat.exists_infinite_primes (u^(k+11)+1))).2⟩

abbrev point (d u : ℕ) := Fin u × ZMod (fieldPrime (d+2) u)
theorem cols_fit (d u : ℕ) (hu : 0<u) : u≤fieldPrime (d+2) u :=
  (by simpa using
    (Nat.pow_le_pow_right hu (show 1 ≤ d+2+11 by omega)).trans (prime_spec (d+2) u hu).2.1.le)

noncomputable abbrev canonicalEdges (d u : ℕ) (hu : 0<u) : Finset (Finset (point d u)) :=
  edgeFamily d (cols_fit d u hu)
noncomputable abbrev canonicalLetters (d u : ℕ) (hu : 0<u) : Finset (Finset (point d u)) :=
  alphabet d (cols_fit d u hu)

private theorem int_budget {n D g : ℕ} {C : ℝ} (cap : C≤(D:ℝ))
    (size : (g:ℝ)≤ C*(n:ℝ)) : g≤D*n := by
  exact_mod_cast size.trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg n))

/-- Single-output and exact-cover bounds, including the logarithmic loss,
for every sufficiently large real clause-density budget. -/
theorem explicit_all_real (d : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ M : ℕ, ∀ᶠ C : ℝ in atTop,
    ∃ u : ℕ, M≤u ∧ ∃ hu : 0<u,
      let p := fieldPrime (d+2) u
      let R := canonicalLetters d u hu
      let H := canonicalEdges d u hu
      ∀ t : ℕ, (∀ z∈assignments t R, models (input t H) z) ∧
      (∀ G : Formula (Fin t × point d u),
        (G.card:ℝ) ≤ C*((t*(u*p):ℕ):ℝ) →
        (∀ D∈G,D.card≤d+2) → (∀ z,models G z → models (input t H) z) →
        (((assignments t R).filter (models G)).card:ℝ) / ((assignments t R).card:ℝ) ≤
          Real.exp (-(c*((t*(u*p):ℕ):ℝ)*Real.log C / C^(1/((d+1:ℕ):ℝ))))) ∧
      (∀ m (G : Fin m → Formula (Fin t × point d u)),
        (∀ i,((G i).card:ℝ)≤ C*((t*(u*p):ℕ):ℝ)) →
        (∀ i,∀ D∈G i,D.card≤d+2) →
        (∀ z, models (input t H) z ↔ ∃ i,models (G i) z) →
        Real.exp (c*((t*(u*p):ℕ):ℝ)*Real.log C / C^(1/((d+1:ℕ):ℝ))) ≤ m) := by
  obtain ⟨c,c0,sc⟩ := real_scale d
  refine ⟨c,c0,?_⟩
  intro M
  filter_upwards [sc M] with C pick
  obtain ⟨u,Mu,hu,kfit,large,act,cap,est⟩ := pick
  let p := fieldPrime (d+2) u
  obtain ⟨_,fits,_,_,power,_⟩ := parameters d u hu kfit large act
  let R := canonicalLetters d u hu
  let H := canonicalEdges d u hu
  refine ⟨u,Mu,hu,?_⟩
  dsimp only
  intro t
  let n := t*(u*p)
  let r := c*((n:ℕ):ℝ)*Real.log C / C^(1/((d+1:ℕ):ℝ))
  have lim : (rateFraction d u)^((t:ℝ)/(24*(d+2:ℕ))) ≤ Real.exp (-r) := by
    simpa only [r,n,p,Nat.cast_mul] using est t
  have non : R.Nonempty := alpha_non d fits
  refine ⟨assignments_sound (t:=t) H R (edge_safe d fits),?_,?_⟩
  · intro G size wid sound
    have one := one_piece d fits kfit large power act G (int_budget cap size) wid sound
    have pos : 0<((assignments t R).card:ℝ) := by
      rw [assignments_card,Nat.cast_pow]; exact pow_pos (by exact_mod_cast card_pos.mpr non) _
    apply (div_le_iff₀ pos).2
    apply one.trans
    change ((assignments t R).card:ℝ)*(rateFraction d u)^_ ≤ Real.exp (-r)*((assignments t R).card:ℝ)
    rw [mul_comm (Real.exp (-r))]
    exact mul_le_mul_of_nonneg_left lim pos.le
  · intro m G size wid cov
    have low := cover_bound d fits kfit large power act G (fun i=>int_budget cap (size i)) wid cov
    rw [Fintype.card_fin] at low
    have h := low.trans (mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg m))
    rw [Real.exp_neg,←div_eq_mul_inv] at h
    simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos r)).mp h

#print axioms explicit_all_real

/-- Every feasible sparsifier in the original model must obey the optimum
density lower bound, now witnessed solely by the explicit prime-field blocks. -/
theorem explicit_density_lower (d : ℕ) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ →
      Phase3.DensityRate.SparsifiesAt (d+2) C ε →
      a*(Real.log (1/ε)/ε)^(d+1)≤C := by
  let k := d+2
  have hk : 2≤k := by dsimp [k];omega
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply FixedWidthKernel.Scale.from_discrete k hk (Phase3.DensityRate.SparsifiesAt k)
    (96*(k:ℝ)*Real.log 2) (by positivity)
  let M := k+48*(d+2)*(d+1)^2+(numerator d)^2+numerator d
  filter_upwards [eventually_ge_atTop M] with u hu
  intro C ε ep cap feasible
  have big : (numerator d)^2≤u := by dsimp [M] at hu;omega
  have up : 0<u := by dsimp [M] at hu;omega
  have sz : d+2≤u := by dsimp [M,k] at hu;omega
  have large : 48*(d+2)*(d+1)^2≤u := by dsimp [M] at hu;omega
  have act : numerator d≤u := by dsimp [M] at hu;omega
  obtain ⟨_,fits,_,_,power,_⟩ := parameters d u up sz large act
  let p := fieldPrime k u
  let h := u*p
  let V := point d u
  let R := canonicalLetters d u up
  let H := canonicalEdges d u up
  let D := densityBudget h k
  obtain ⟨hlo,hhi⟩:=prime_height k u up
  have castV : Fintype.card V = h := by simp only [V,point,h,p,k,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  have vp : 0 < Fintype.card V := by rw [castV]; exact Nat.mul_pos up (prime_spec k u up).1.pos
  have mb := budget_mono (show 0<FixedWidthKernel.Scale.height k u by exact pow_pos up _)
      (show 0<k by omega) hlo
  have capD : C ≤ (D:ℝ) := cap.trans (by exact_mod_cast mb)
  have bp : 0<rateFraction d u := (rate_range sz act).1
  have rate := ExactWidth.Cover.visible_rate H R k D (rateFraction d u) (24*(k:ℝ)) C ε
    vp (alpha_non d fits) bp (by positivity) capD (fun e he => holes_width _ _ e he) (edge_inputs d fits sz)
    (edge_safe d fits) (by
      intro t G hG wid sound
      have g : G.card ≤ D*(t*h) := by
        change G.card ≤ t*Fintype.card V*D at hG
        simpa only [castV,mul_comm D] using hG
      have one:=one_piece d fits sz large power act G g wid sound
      simpa only [R,models_card,assignments_card,Nat.cast_pow] using one) feasible
  let v := (u:ℝ)/numerator d
  have inv : (rateFraction d u)⁻¹=v := by rw [fraction_eq,inv_div]
  rw [Real.logb,inv,castV] at rate
  have raw := (div_le_iff₀ log2).mp rate
  have l := log_numerator d u up big
  change Real.log (((k-1:ℕ):ℝ)*u/k) ≤ 2*Real.log v at l
  have realHeight : (h:ℝ) ≤ 2*(FixedWidthKernel.Scale.height k u:ℝ) := by exact_mod_cast hhi
  have mul := mul_le_mul_of_nonneg_left realHeight (show 0≤24*(k:ℝ)*ε*Real.log 2 by positivity)
  linarith only [l,raw,mul]

#print axioms explicit_density_lower
end ExplicitCNF.Scale
