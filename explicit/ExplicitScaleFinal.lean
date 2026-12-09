import ExplicitScale
import ExplicitEndpoint
import KSampleCover

/-! The all-real density statement uses the canonical finite-field blocks with
prime p > s^k and genuine assignments on the original Boolean variables. -/
namespace ExplicitCNF.Scale
open Finset Filter Phase3.StandardModel Phase9.LocalBarrier Phase9.MainBound ExactWidth.Prefix
open scoped Classical

instance canonicalPrimeFact (k u : ℕ) : Fact (fieldPrime k u).Prime :=
  ⟨(Nat.find_spec (Nat.exists_infinite_primes (u^k+1))).2⟩

abbrev point (d u : ℕ) := Fin u × ZMod (fieldPrime (d+2) u)

theorem cols_fit (d u : ℕ) (hu : 0<u) : u ≤ fieldPrime (d+2) u :=
  (by simpa using
    (Nat.pow_le_pow_right hu (show 1 ≤ d+2 by omega)).trans (prime_spec (d+2) u hu).2.1.le)

noncomputable abbrev canonicalEdges (d u : ℕ) (hu : 0<u) : Finset (Finset (point d u)) :=
  edgeFamily d (cols_fit d u hu)
noncomputable abbrev canonicalLetters (d u : ℕ) (hu : 0<u) : Finset (Finset (point d u)) :=
  alphabet d (cols_fit d u hu)

private theorem int_budget {n D g : ℕ} {C : ℝ} (cap : C ≤ (D:ℝ))
    (size : (g:ℝ) ≤ C*(n:ℝ)) : g ≤ D*n := by
  exact_mod_cast size.trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg n))

/-- Single-output and exact-cover bounds in base two with explicit coefficient
c_k = 1 / (3072 * k^2 * (k+1) * (k-1)) exposed directly in the statement. -/
theorem explicit_all_real_polyk (d : ℕ) :
    ∀ M : ℕ, ∀ᶠ C : ℝ in atTop,
    ∃ u : ℕ, M≤u ∧ ∃ hu : 0<u,
      let k := d+2
      let p := fieldPrime k u
      let R := canonicalLetters d u hu
      let H := canonicalEdges d u hu
      ∀ t : ℕ, (∀ z ∈ assignments t R, models (input t H) z) ∧
      (∀ G : Formula (Fin t × point d u),
        (G.card:ℝ) ≤ C*((t*(u*p):ℕ):ℝ) →
        (∀ D ∈ G, D.card ≤ k) → (∀ z, models G z → models (input t H) z) →
        (((assignments t R).filter (models G)).card:ℝ) / ((assignments t R).card:ℝ) ≤
          (2:ℝ)^(-(explicitRateConst k*((t*(u*p):ℕ):ℝ)*Real.logb 2 C / C^(1/((d+1:ℕ):ℝ))))) ∧
      (∀ m (G : Fin m → Formula (Fin t × point d u)),
        (∀ i, ((G i).card:ℝ) ≤ C*((t*(u*p):ℕ):ℝ)) →
        (∀ i, ∀ D ∈ G i, D.card ≤ k) →
        (∀ z, models (input t H) z ↔ ∃ i, models (G i) z) →
        (2:ℝ)^(explicitRateConst k*((t*(u*p):ℕ):ℝ)*Real.logb 2 C / C^(1/((d+1:ℕ):ℝ))) ≤ m) := by
  let k := d+2
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro M
  filter_upwards [real_scale d M] with C pick
  obtain ⟨u, Mu, hu, kfit, large, act, cap, est⟩ := pick
  let p := fieldPrime k u
  obtain ⟨_, fits, _, _, power, _⟩ := parameters d u hu kfit large act
  let R := canonicalLetters d u hu
  let H := canonicalEdges d u hu
  refine ⟨u, Mu, hu, ?_⟩
  dsimp only
  intro t
  let n := t*(u*p)
  let r := explicitRateConst k * ((n:ℕ):ℝ) * Real.log C / C^(1/((d+1:ℕ):ℝ))
  let r2 := explicitRateConst k * ((n:ℕ):ℝ) * Real.logb 2 C / C^(1/((d+1:ℕ):ℝ))
  have eq2 : (2:ℝ)^r2 = Real.exp r := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp [r, r2, Real.logb]
    field_simp [log2.ne']
  have eq2n : (2:ℝ)^(-r2) = Real.exp (-r) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp [r, r2, Real.logb]
    field_simp [log2.ne']
  have lim : (rateFraction d u)^((t:ℝ)/(24*(k:ℝ))) ≤ (2:ℝ)^(-r2) := by
    rw [eq2n]
    simpa only [r, n, p, k, Nat.cast_mul] using est t
  have non : R.Nonempty := alpha_non d fits
  refine ⟨assignments_sound (t:=t) H R (edge_safe d fits), ?_, ?_⟩
  · intro G size wid sound
    have one := one_piece d fits kfit large power act G (int_budget cap size) wid sound
    have pos : 0 < ((assignments t R).card:ℝ) := by
      rw [assignments_card, Nat.cast_pow]; exact pow_pos (by exact_mod_cast card_pos.mpr non) _
    apply (div_le_iff₀ pos).2
    apply one.trans
    change ((assignments t R).card:ℝ) * (rateFraction d u)^_ ≤
      (2:ℝ)^(-r2) * ((assignments t R).card:ℝ)
    rw [mul_comm ((2:ℝ)^(-r2))]
    exact mul_le_mul_of_nonneg_left lim pos.le
  · intro m G size wid cov
    have low := cover_bound d fits kfit large power act G (fun i => int_budget cap (size i)) wid cov
    rw [Fintype.card_fin] at low
    have h := low.trans (mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg m))
    rw [eq2n, Real.exp_neg, ←div_eq_mul_inv] at h
    rw [eq2]
    simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos r)).mp h

#print axioms explicit_all_real_polyk

/-- Single-output and exact-cover bounds, including the logarithmic loss,
for every sufficiently large real clause-density budget with explicit c_k. -/
theorem explicit_all_real (d : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ M : ℕ, ∀ᶠ C : ℝ in atTop,
    ∃ u : ℕ, M≤u ∧ ∃ hu : 0<u,
      let p := fieldPrime (d+2) u
      let R := canonicalLetters d u hu
      let H := canonicalEdges d u hu
      ∀ t : ℕ, (∀ z ∈ assignments t R, models (input t H) z) ∧
      (∀ G : Formula (Fin t × point d u),
        (G.card:ℝ) ≤ C*((t*(u*p):ℕ):ℝ) →
        (∀ D ∈ G, D.card ≤ d+2) → (∀ z, models G z → models (input t H) z) →
        (((assignments t R).filter (models G)).card:ℝ) / ((assignments t R).card:ℝ) ≤
          Real.exp (-(c*((t*(u*p):ℕ):ℝ)*Real.log C / C^(1/((d+1:ℕ):ℝ))))) ∧
      (∀ m (G : Fin m → Formula (Fin t × point d u)),
        (∀ i, ((G i).card:ℝ) ≤ C*((t*(u*p):ℕ):ℝ)) →
        (∀ i, ∀ D ∈ G i, D.card ≤ d+2) →
        (∀ z, models (input t H) z ↔ ∃ i, models (G i) z) →
        Real.exp (c*((t*(u*p):ℕ):ℝ)*Real.log C / C^(1/((d+1:ℕ):ℝ))) ≤ m) := by
  let k := d+2
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨explicitRateConst k, explicitRateConst_pos (by dsimp [k]; omega), ?_⟩
  intro M
  filter_upwards [explicit_all_real_polyk d M] with C hC
  obtain ⟨u, Mu, hu, rest⟩ := hC
  refine ⟨u, Mu, hu, fun t => ?_⟩
  obtain ⟨hs, hone, hcov⟩ := rest t
  have eq2 : (2:ℝ)^(explicitRateConst (d+2)*((t*(u*fieldPrime (d+2) u):ℕ):ℝ)*Real.logb 2 C / C^(1/((d+1:ℕ):ℝ))) =
      Real.exp (explicitRateConst (d+2)*((t*(u*fieldPrime (d+2) u):ℕ):ℝ)*Real.log C / C^(1/((d+1:ℕ):ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1; simp only [Real.logb]; field_simp [log2.ne']
  have eq2n : (2:ℝ)^(-(explicitRateConst (d+2)*((t*(u*fieldPrime (d+2) u):ℕ):ℝ)*Real.logb 2 C / C^(1/((d+1:ℕ):ℝ)))) =
      Real.exp (-(explicitRateConst (d+2)*((t*(u*fieldPrime (d+2) u):ℕ):ℝ)*Real.log C / C^(1/((d+1:ℕ):ℝ)))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1; simp only [Real.logb]; field_simp [log2.ne']
  exact ⟨hs, fun G sz wd sd => by rw [←eq2n]; exact hone G sz wd sd,
    fun m G sz wd cv => by rw [←eq2]; exact hcov m G sz wd cv⟩

#print axioms explicit_all_real

/-- Quantitative lower bound on the full signed model with explicit polynomial
width dependence 1 / (3072 * k^2 * (k+1)) inside the (k-1)-th power. -/
theorem explicit_density_lower_polyk (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C ε : ℝ, 0 < ε → ε ≤ δ →
      Phase3.DensityRate.SparsifiesAt (d+2) C ε →
      (Real.logb 2 (1/ε) / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * ε))^(d+1) ≤ C := by
  let k := d+2
  apply explicit_from_discrete d (Phase3.DensityRate.SparsifiesAt k)
  let M := k + 48*(d+2)*(d+1)^2 + numerator d + 1
  filter_upwards [eventually_ge_atTop M] with u hu
  intro C ε _ cap feasible
  have up : 0 < u := by dsimp [M] at hu; omega
  have sz : d+2 ≤ u := by dsimp [M, k] at hu; omega
  have large : 48*(d+2)*(d+1)^2 ≤ u := by dsimp [M] at hu; omega
  have act : numerator d ≤ u := by dsimp [M] at hu; omega
  obtain ⟨_, fits, _, _, power, _⟩ := parameters d u up sz large act
  let p := fieldPrime k u
  let h := u*p
  let V := point d u
  let R := canonicalLetters d u up
  let H := canonicalEdges d u up
  let D := densityBudget h k
  have castV : Fintype.card V = h := by
    simp only [V, point, h, p, k, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have vp : 0 < Fintype.card V := by
    rw [castV]; exact Nat.mul_pos up (prime_spec k u up).1.pos
  have bp : 0 < rateFraction d u := (rate_range sz act).1
  have rate := ExactWidth.Cover.visible_rate H R k D (rateFraction d u) (24*(k:ℝ)) C ε
    vp (alpha_non d fits) bp (by positivity) cap (fun e he => holes_width _ _ e he)
    (edge_inputs d fits sz) (edge_safe d fits) (by
      intro t G hG wid sound
      have g : G.card ≤ D*(t*h) := by
        change G.card ≤ t*Fintype.card V*D at hG
        simpa only [castV, mul_comm D] using hG
      have one := one_piece d fits sz large power act G g wid sound
      simpa only [R, models_card, assignments_card, Nat.cast_pow] using one) feasible
  have inv : (rateFraction d u)⁻¹ = (u:ℝ) / numerator d := by rw [fraction_eq, inv_div]
  rw [inv, castV] at rate
  exact rate

#print axioms explicit_density_lower_polyk

/-- Every feasible sparsifier in the original model obeys the optimal density
lower bound in natural-logarithm form, witnessed solely by the p > s^k blocks. -/
theorem explicit_density_lower (d : ℕ) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ →
      Phase3.DensityRate.SparsifiesAt (d+2) C ε →
      a*(Real.log (1/ε)/ε)^(d+1) ≤ C := by
  obtain ⟨δ, dp, lo⟩ := explicit_density_lower_polyk d
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 1 / (3072 * Real.log 2 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ))
  refine ⟨c^(d+1), δ, by dsimp [c]; positivity, dp, ?_⟩
  intro C ε ep es feas
  have h := lo C ε ep es feas
  have eqb : c * (Real.log (1/ε)/ε) =
      Real.logb 2 (1/ε) / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * ε) := by
    rw [Real.logb]
    dsimp [c]
    have hd2 : (0:ℝ) < ((d+2:ℕ):ℝ) := by positivity
    have hd3 : (0:ℝ) < ((d+3:ℕ):ℝ) := by positivity
    field_simp [log2.ne', hd2.ne', hd3.ne', ep.ne']
  rw [←mul_pow, eqb]
  exact h

#print axioms explicit_density_lower
end ExplicitCNF.Scale
