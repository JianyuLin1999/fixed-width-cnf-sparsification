import ExplicitScaleFinal
import ExplicitClassifier
import ExplicitAux
import UpperFinal

/-! Feasibility restricted to powers of the deterministic p > s^k blocks,
explicit polynomial k-dependence inside the (k-1)-th power, and extension to
outputs with existential auxiliary variables. -/
namespace ExplicitCNF.Release
open Finset Filter Phase3.StandardModel Phase9.MainBound
open ExplicitCNF.Scale ExplicitCNF.Aux

def FamilyFeasible (d : ℕ) (C ε : ℝ) : Prop :=
  ∀ u : ℕ, ∀ hu : 0<u, ∃ (A : ℝ) (e : ℕ), 0<A ∧ ∀ᶠ t : ℕ in atTop,
    let n := (u*fieldPrime (d+2) u)*t
    ∃ m : ℕ, ∃ G : Fin m → Formula (Fin t × point d u),
      (∀ i, ((G i).card:ℝ) ≤ C*(n:ℝ)) ∧ (∀ i, ∀ D ∈ G i, D.card ≤ d+2) ∧
      (∀ z, models (input t (canonicalEdges d u hu)) z ↔ ∃ i, models (G i) z) ∧
      (m:ℝ) ≤ A*(1+(n:ℝ))^e*(2:ℝ)^(ε*(n:ℝ))

/-- Restricted feasibility allowing up to γ*n existential auxiliary variables per output. -/
def AuxFamilyFeasible (d : ℕ) (C ε γ : ℝ) : Prop :=
  ∀ u : ℕ, ∀ hu : 0<u, ∃ (A : ℝ) (e : ℕ), 0<A ∧ ∀ᶠ t : ℕ in atTop,
    let n := (u*fieldPrime (d+2) u)*t
    ∃ m a : ℕ, (a:ℝ) ≤ γ*(n:ℝ) ∧
      AuxCover (input t (canonicalEdges d u hu)) (d+2) n a C m ∧
      (m:ℝ) ≤ A*(1+(n:ℝ))^e*(2:ℝ)^(ε*(n:ℝ))

theorem aux_family_to_same_var {d : ℕ} {C ε γ : ℝ}
    (hyp : AuxFamilyFeasible d C ε γ) : FamilyFeasible d C (ε + γ) := by
  intro u hu
  obtain ⟨A, e, hA, works⟩ := hyp u hu
  refine ⟨A, e, hA, ?_⟩
  filter_upwards [works] with t ok
  let n := (u*fieldPrime (d+2) u)*t
  obtain ⟨m, a, ha, hcov, hm⟩ := ok
  obtain ⟨G, hGcov, hGwid, hGsz⟩ := elim_aux_cover hcov
  refine ⟨m * 2^a, G, hGsz, hGwid, hGcov, ?_⟩
  have h2a : ((2^a : ℕ):ℝ) ≤ (2:ℝ)^(γ*(n:ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two ha
  calc
    ((m * 2^a : ℕ):ℝ) = (m:ℝ) * ((2^a : ℕ):ℝ) := by push_cast; ring
    _ ≤ (A*(1+(n:ℝ))^e*(2:ℝ)^(ε*(n:ℝ))) * (2:ℝ)^(γ*(n:ℝ)) :=
      mul_le_mul hm h2a (by positivity) (by positivity)
    _ = A*(1+(n:ℝ))^e*((2:ℝ)^(ε*(n:ℝ))*(2:ℝ)^(γ*(n:ℝ))) := by ring
    _ = A*(1+(n:ℝ))^e*(2:ℝ)^((ε+γ)*(n:ℝ)) := by
      rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 2; ring

private theorem family_block_rate (d u : ℕ) (hu : 0<u) (ks : d+2≤u)
    (large : 48*(d+2)*(d+1)^2≤u) (act : numerator d≤u)
    {C ε : ℝ} (cap : C ≤ (densityBudget (u*fieldPrime (d+2) u) (d+2):ℝ))
    (hyp : FamilyFeasible d C ε) :
    Real.logb 2 ((u:ℝ) / numerator d) ≤
      24*((d+2:ℕ):ℝ)*ε*((u*fieldPrime (d+2) u:ℕ):ℝ) := by
  let h := u*fieldPrime (d+2) u
  let β := rateFraction d u
  let w : ℝ := 24*((d+2:ℕ):ℝ)
  have wp : 0 < w := by dsimp [w]; positivity
  have bp : 0 < β := (rate_range ks act).1
  let b := β⁻¹^(1/w)
  have hb : 0 < b := Real.rpow_pos_of_pos (inv_pos.mpr bp) _
  have cancel (t : ℕ) : b^t * β^((t:ℝ)/w) = 1 := by
    dsimp [b]
    rw [←Real.rpow_mul_natCast (inv_nonneg.mpr bp.le), Real.inv_rpow bp.le]
    rw [show (1/w)*t = (t:ℝ)/w by ring]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos bp _).ne'
  obtain ⟨A, e, ap, works⟩ := hyp u hu
  obtain ⟨_, fits, _, _, powle, _⟩ := parameters d u hu ks large act
  have hbnd : Real.logb 2 b ≤ ε*(h:ℝ) := by
    apply Phase3.DensityRate.rate_of_finite (d:=h) (p:=e) hb ap
    filter_upwards [works] with t ok
    obtain ⟨m, G, sz, wid, cov, mc⟩ := ok
    have budget (i : Fin m) : (G i).card ≤ densityBudget h (d+2)*(t*h) := by
      have bnd := (sz i).trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
      exact_mod_cast (by simpa [h, Nat.mul_comm] using bnd :
        ((G i).card:ℝ) ≤ (densityBudget h (d+2):ℝ)*((t*h:ℕ):ℝ))
    have bound := cover_bound d fits ks large powle act G budget wid cov
    rw [Fintype.card_fin] at bound
    have z : b^t * β^((t:ℝ)/w) ≤ (m:ℝ) * β^((t:ℝ)/w) := (cancel t).le.trans bound
    exact (le_of_mul_le_mul_right z (Real.rpow_pos_of_pos bp _)).trans mc
  have logs : Real.logb 2 β⁻¹ / w ≤ ε*(h:ℝ) := by
    dsimp [b, Real.logb] at hbnd ⊢
    rw [Real.log_rpow (inv_pos.mpr bp)] at hbnd
    convert hbnd using 1; ring
  have inv : β⁻¹ = (u:ℝ) / numerator d := by dsimp [β]; rw [fraction_eq, inv_div]
  rw [inv] at logs
  calc Real.logb 2 ((u:ℝ) / numerator d) ≤ ε*(h:ℝ)*w := (div_le_iff₀ wp).mp logs
       _ = _ := by dsimp [h, w]; ring

/-- Explicit polynomial k-dependence for the restricted explicit polynomial family. -/
theorem family_density_lower_polyk (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ →
      FamilyFeasible d C ε →
      (Real.logb 2 (1/ε) / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * ε))^(d+1) ≤ C := by
  let k := d+2
  apply explicit_from_discrete d (FamilyFeasible d)
  let M := k + 48*(d+2)*(d+1)^2 + numerator d + 1
  filter_upwards [eventually_ge_atTop M] with u hu
  intro C ε _ cap feasible
  have up : 0 < u := by dsimp [M] at hu; omega
  have sz : d+2 ≤ u := by dsimp [M, k] at hu; omega
  have large : 48*(d+2)*(d+1)^2 ≤ u := by dsimp [M] at hu; omega
  have act : numerator d ≤ u := by dsimp [M] at hu; omega
  exact family_block_rate d u up sz large act cap feasible

theorem family_density_lower (d : ℕ) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ →
      FamilyFeasible d C ε →
      a*(Real.log (1/ε)/ε)^(d+1) ≤ C := by
  obtain ⟨δ, dp, lo⟩ := family_density_lower_polyk d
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

/-- Explicit lower bound when every output may use up to γ*n auxiliary existential variables. -/
theorem aux_family_density_lower_log2 (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C ε γ : ℝ, 0 < ε + γ → ε + γ ≤ δ →
      AuxFamilyFeasible d C ε γ →
      (Real.logb 2 (1/(ε+γ)) / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * (ε+γ)))^(d+1) ≤ C := by
  obtain ⟨δ, dp, lo⟩ := family_density_lower_polyk d
  exact ⟨δ, dp, fun C ε γ ep es hf => lo C (ε+γ) ep es (aux_family_to_same_var hf)⟩

/-- Allowing up to ε*n auxiliary existential variables per output preserves the optimal order. -/
theorem aux_eps_density_lower_log2 (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C ε : ℝ, 0 < ε → ε ≤ δ →
      AuxFamilyFeasible d C ε ε →
      (Real.logb 2 (1/(2*ε)) / (6144 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * ε))^(d+1) ≤ C := by
  obtain ⟨δ, dp, lo⟩ := aux_family_density_lower_log2 d
  refine ⟨δ/2, by positivity, ?_⟩
  intro C ε ep es hf
  have h := lo C ε ε (by linarith) (by linarith) hf
  have h2 : ε + ε = 2 * ε := by ring
  rw [h2] at h
  convert h using 2
  ring

#print axioms family_density_lower_polyk
#print axioms family_density_lower
#print axioms aux_family_density_lower_log2
#print axioms aux_eps_density_lower_log2
end ExplicitCNF.Release

/-! Combined proof of the optimal density profile with explicit lower constant
a_k = (3072 * k^2 * (k+1))^(-(k-1)) and Calabro's matching signed upper bound. -/
namespace ExplicitCNF.Release
open Phase3.DensityRate ExactWidth

theorem explicit_general_tight_log2 (d : ℕ) :
    ∃ a b δ : ℝ, 0<a ∧ 0<b ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      let k := d+2
      let L := (Real.logb 2 (1/ε)/ε)^(k-1)
      (∀ C : ℝ, SparsifiesAt k C ε → a*L ≤ C) ∧
      (∃ C : ℝ, C ∈ Optimum.feasible k ε ∧ C ≤ b*L) ∧
      a*L ≤ Optimum.density k ε ∧ Optimum.density k ε ≤ b*L := by
  let k := d+2
  have hk : 2≤k := by dsimp [k]; omega
  obtain ⟨δ, dp, lo⟩ := ExplicitCNF.Scale.explicit_density_lower_polyk d
  obtain ⟨b, σ, bp, sp, up⟩ := Upper.occurrence_upper k hk
  let s := (Real.log 2)^(k-1)
  have hp : 0 < s := pow_pos (Real.log_pos (by norm_num)) _
  let ak : ℝ := (1 / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ)))^(d+1)
  have akp : 0 < ak := by dsimp [ak]; positivity
  refine ⟨ak, 2*(b*s), min δ σ, akp, by positivity, lt_min dp sp, ?_⟩
  intro ε ep es
  dsimp only
  let L := (Real.logb 2 (1/ε)/ε)^(k-1)
  have low (C : ℝ) (feas : SparsifiesAt k C ε) : ak*L ≤ C := by
    have h := lo C ε ep (es.trans (min_le_left ..)) feas
    have eq1 : ak * L = (Real.logb 2 (1/ε) / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * ε))^(d+1) := by
      dsimp [ak, L, k]
      rw [←mul_pow]
      congr 1
      ring
    rwa [eq1]
  obtain ⟨D, Dworks, cost⟩ := up ε ep (es.trans (min_le_right ..))
  let C := 2*(D:ℝ)
  have nn : 0 ≤ C := by dsimp [C]; positivity
  have ok : C ∈ Optimum.feasible k ε := ⟨nn, density_of_occurrences Dworks⟩
  have hi : C ≤ 2*(b*s)*L := by
    rw [Optimum.profile_base_two] at cost
    dsimp [C, L, s]
    linarith only [mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨low, ⟨C, ok, hi⟩, Optimum.lower ⟨C, ok⟩ (fun _ _ h => low _ h),
    (Optimum.upper nn ok.2).trans hi⟩

#print axioms explicit_general_tight_log2

/-- Headline theorem with explicit lower constant a_k = (3072*k^2*(k+1))^(-(k-1))
exposed directly in the statement, paired with Calabro's matching signed upper bound. -/
theorem explicit_density_tight_polyk_log2 (d : ℕ) :
    ∃ b δ : ℝ, 0<b ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      let k := d+2
      let a : ℝ := (1 / (3072 * (k:ℝ)^2 * ((k+1:ℕ):ℝ)))^(k-1)
      let L := (Real.logb 2 (1/ε)/ε)^(k-1)
      (∀ C : ℝ, FamilyFeasible d C ε → a*L ≤ C) ∧
      (∃ C : ℝ, C ∈ Optimum.feasible k ε ∧ C ≤ b*L) ∧
      a*L ≤ Optimum.density k ε ∧ Optimum.density k ε ≤ b*L := by
  let k := d+2
  have hk : 2≤k := by dsimp [k]; omega
  obtain ⟨η, ηp, fl⟩ := family_density_lower_polyk d
  obtain ⟨δ, dp, lo⟩ := ExplicitCNF.Scale.explicit_density_lower_polyk d
  obtain ⟨b, σ, bp, sp, up⟩ := Upper.occurrence_upper k hk
  let s := (Real.log 2)^(k-1)
  have hp : 0 < s := pow_pos (Real.log_pos (by norm_num)) _
  let ak : ℝ := (1 / (3072 * (k:ℝ)^2 * ((k+1:ℕ):ℝ)))^(k-1)
  refine ⟨2*(b*s), min η (min δ σ), by positivity, lt_min ηp (lt_min dp sp), ?_⟩
  intro ε ep small
  dsimp only
  let L := (Real.logb 2 (1/ε)/ε)^(k-1)
  have eq1 : ak * L = (Real.logb 2 (1/ε) / (3072 * ((d+2:ℕ):ℝ)^2 * ((d+3:ℕ):ℝ) * ε))^(d+1) := by
    dsimp [ak, L, k]
    rw [←mul_pow]
    congr 1
    ring
  have low_fam (C : ℝ) (feas : FamilyFeasible d C ε) : ak*L ≤ C := by
    rw [eq1]
    exact fl C ε ep (small.trans (min_le_left ..)) feas
  have low_gen (C : ℝ) (feas : SparsifiesAt k C ε) : ak*L ≤ C := by
    rw [eq1]
    exact lo C ε ep (small.trans ((min_le_right ..).trans (min_le_left ..))) feas
  obtain ⟨D, Dworks, cost⟩ := up ε ep (small.trans ((min_le_right ..).trans (min_le_right ..)))
  let C := 2*(D:ℝ)
  have nn : 0 ≤ C := by dsimp [C]; positivity
  have ok : C ∈ Optimum.feasible k ε := ⟨nn, density_of_occurrences Dworks⟩
  have hi : C ≤ 2*(b*s)*L := by
    rw [Optimum.profile_base_two] at cost
    dsimp [C, L, s]
    linarith only [mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨low_fam, ⟨C, ok, hi⟩, Optimum.lower ⟨C, ok⟩ (fun _ _ h => low_gen _ h),
    (Optimum.upper nn ok.2).trans hi⟩

#print axioms explicit_density_tight_polyk_log2

/-- Backward-compatible headline theorem with existential lower constant. -/
theorem explicit_density_tight_log2 (d : ℕ) :
    ∃ a b δ : ℝ, 0<a ∧ 0<b ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      let k := d+2
      let L := (Real.logb 2 (1/ε)/ε)^(k-1)
      (∀ C : ℝ, FamilyFeasible d C ε → a*L ≤ C) ∧
      (∃ C : ℝ, C ∈ Optimum.feasible k ε ∧ C ≤ b*L) ∧
      a*L ≤ Optimum.density k ε ∧ Optimum.density k ε ≤ b*L := by
  obtain ⟨b, δ, bp, dp, h⟩ := explicit_density_tight_polyk_log2 d
  let k := d+2
  let a : ℝ := (1 / (3072 * (k:ℝ)^2 * ((k+1:ℕ):ℝ)))^(k-1)
  have ap : 0 < a := by dsimp [a, k]; positivity
  exact ⟨a, b, δ, ap, bp, dp, h⟩

#print axioms explicit_density_tight_log2
end ExplicitCNF.Release
