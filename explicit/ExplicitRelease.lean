import ExplicitScaleFinal
import ExplicitClassifier
import UpperFinal

/-! Feasibility restricted to powers of the deterministic blocks. Even the
polynomial prefactor and the starting repetition count can depend on the block. -/
namespace ExplicitCNF.Release
open Finset Filter Phase3.StandardModel Phase9.MainBound
open ExplicitCNF.Scale

def FamilyFeasible (d : ℕ) (C ε : ℝ) : Prop :=
  ∀ u : ℕ, ∀ hu : 0<u, ∃ (A : ℝ) (e : ℕ), 0<A ∧ ∀ᶠ t : ℕ in atTop,
    let n := (u*fieldPrime (d+2) u)*t
    ∃ m : ℕ, ∃ G : Fin m → Formula (Fin t × point d u),
      (∀ i,((G i).card:ℝ)≤C*(n:ℝ)) ∧ (∀ i,∀ D∈G i,D.card≤d+2) ∧
      (∀ z,models (input t (canonicalEdges d u hu)) z ↔ ∃ i,models (G i) z) ∧
      (m:ℝ)≤A*(1+(n:ℝ))^e*(2:ℝ)^(ε*(n:ℝ))

private theorem family_block_rate (d u : ℕ) (hu : 0<u) (ks : d+2≤u)
    (large : 48*(d+2)*(d+1)^2≤u) (act : numerator d≤u)
    {C ε : ℝ} (cap : C≤(densityBudget (u*fieldPrime (d+2) u) (d+2):ℝ))
    (hyp : FamilyFeasible d C ε) :
    Real.logb 2 (rateFraction d u)⁻¹ ≤
      24*(d+2:ℕ)*ε*((u*fieldPrime (d+2) u:ℕ):ℝ) := by
  let h := u*fieldPrime (d+2) u
  let β := rateFraction d u
  let w : ℝ := 24*(d+2:ℕ)
  have wp : 0<w := by dsimp [w]; positivity
  have bp : 0<β := (rate_range ks act).1
  let b:=β⁻¹^(1/w)
  have hb : 0<b := Real.rpow_pos_of_pos (inv_pos.mpr bp) _
  have cancel (t : ℕ) : b^t * β^((t:ℝ)/w) = 1 := by
    dsimp [b]
    rw [←Real.rpow_mul_natCast (inv_nonneg.mpr bp.le),Real.inv_rpow bp.le]
    rw [show (1/w)*t=(t:ℝ)/w by ring]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos bp _).ne'
  obtain ⟨A,e,ap,works⟩ := hyp u hu
  obtain ⟨_,fits,_,_,powle,_⟩ := parameters d u hu ks large act
  have hbnd : Real.logb 2 b ≤ ε*(h:ℝ) := by
    apply Phase3.DensityRate.rate_of_finite (d:=h) (p:=e) hb ap
    filter_upwards [works] with t ok
    obtain ⟨m,G,sz,wid,cov,mc⟩ := ok
    have budget (i : Fin m) : (G i).card ≤ densityBudget h (d+2)*(t*h) := by
      have bnd := (sz i).trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
      exact_mod_cast (by simpa [h,Nat.mul_comm] using bnd :
        ((G i).card:ℝ) ≤ (densityBudget h (d+2):ℝ)*((t*h:ℕ):ℝ))
    have bound := cover_bound d fits ks large powle act G budget wid cov
    rw [Fintype.card_fin] at bound
    have z : b^t*β^((t:ℝ)/w) ≤ (m:ℝ)*β^((t:ℝ)/w) := (cancel t).le.trans bound
    exact (le_of_mul_le_mul_right z (Real.rpow_pos_of_pos bp _)).trans mc
  have logs : Real.logb 2 β⁻¹/w ≤ ε*(h:ℝ) := by
    dsimp [b,Real.logb] at hbnd ⊢
    rw [Real.log_rpow (inv_pos.mpr bp)] at hbnd
    convert hbnd using 1;ring
  calc Real.logb 2 β⁻¹ ≤ ε*(h:ℝ)*w := (div_le_iff₀ wp).mp logs
       _ = _ := by dsimp [h,w];ring

theorem family_density_lower (d : ℕ) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ →
      FamilyFeasible d C ε →
      a*(Real.log (1/ε)/ε)^(d+1)≤C := by
  let k := d+2
  have hk : 2≤k := by dsimp [k];omega
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply FixedWidthKernel.Scale.from_discrete k hk (FamilyFeasible d)
    (96*(k:ℝ)*Real.log 2) (by positivity)
  let M := k+48*(d+2)*(d+1)^2+(numerator d)^2+numerator d
  filter_upwards [eventually_ge_atTop M] with u hu
  intro C ε ep cap feasible
  have big : (numerator d)^2≤u := by dsimp [M] at hu;omega
  have up : 0<u := by dsimp [M] at hu;omega
  have sz : d+2≤u := by dsimp [M,k] at hu;omega
  have large : 48*(d+2)*(d+1)^2≤u := by dsimp [M] at hu;omega
  have act : numerator d≤u := by dsimp [M] at hu;omega
  let p := fieldPrime k u
  let h := u*p
  let D := densityBudget h k
  obtain ⟨hlo,hhi⟩:=prime_height k u up
  have mb := budget_mono (show 0<FixedWidthKernel.Scale.height k u by exact pow_pos up _)
      (show 0<k by omega) hlo
  have capD : C ≤ (D:ℝ) := cap.trans (by exact_mod_cast mb)
  have rate := family_block_rate d u up sz large act capD feasible
  let v := (u:ℝ)/numerator d
  have inv : (rateFraction d u)⁻¹=v := by rw [fraction_eq,inv_div]
  rw [Real.logb,inv] at rate
  have raw := (div_le_iff₀ log2).mp rate
  have l := log_numerator d u up big
  change Real.log (((k-1:ℕ):ℝ)*u/k) ≤ 2*Real.log v at l
  have realHeight : (h:ℝ) ≤ 2*(FixedWidthKernel.Scale.height k u:ℝ) := by exact_mod_cast hhi
  have mul := mul_le_mul_of_nonneg_left realHeight (show 0≤24*(k:ℝ)*ε*Real.log 2 by positivity)
  linarith only [l,raw,mul]


#print axioms family_density_lower
end ExplicitCNF.Release

/-! Combined proof of the optimal density profile. The lower inequality uses
only the explicit prime-field construction. The upper inequality uses the
existing Calabro occurrence estimate and the conversion to total clauses. -/
namespace ExplicitCNF.Release
open Phase3.DensityRate ExactWidth
theorem explicit_general_tight_log2 (d : ℕ) :
    ∃ a b δ : ℝ, 0<a ∧ 0<b ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      let k := d+2
      let L := (Real.logb 2 (1/ε)/ε)^(k-1)
      (∀ C : ℝ, SparsifiesAt k C ε → a*L≤C) ∧
      (∃ C : ℝ, C∈Optimum.feasible k ε ∧ C≤b*L) ∧
      a*L≤Optimum.density k ε ∧ Optimum.density k ε≤b*L := by
  let k := d+2
  have hk : 2≤k := by dsimp [k]; omega
  obtain ⟨a,δ,ap,dp,lo⟩ := ExplicitCNF.Scale.explicit_density_lower d
  obtain ⟨b,σ,bp,sp,up⟩ := Upper.occurrence_upper k hk
  let s := (Real.log 2)^(k-1)
  have hp : 0<s := pow_pos (Real.log_pos (by norm_num)) _
  refine ⟨a*s,2*(b*s),min δ σ,mul_pos ap hp,by positivity,lt_min dp sp,?_⟩
  intro ε ep es
  dsimp only
  let L := (Real.logb 2 (1/ε)/ε)^(k-1)
  have low (C : ℝ) (feas : SparsifiesAt k C ε) : (a*s)*L≤C := by
    have h := lo C ε ep (es.trans (min_le_left ..)) feas
    change a*Optimum.profile k ε≤C at h
    simpa only [Optimum.profile_base_two,mul_assoc,s,L] using h
  obtain ⟨D,Dworks,cost⟩ := up ε ep (es.trans (min_le_right ..))
  let C := 2*(D:ℝ)
  have nn : 0≤C := by dsimp [C]; positivity
  have ok : C∈Optimum.feasible k ε := ⟨nn,density_of_occurrences Dworks⟩
  have hi : C≤2*(b*s)*L := by
    rw [Optimum.profile_base_two] at cost
    dsimp [C,L,s]
    linarith only [mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ)≤2)]
  exact ⟨low,⟨C,ok,hi⟩,Optimum.lower ⟨C,ok⟩ (fun _ _ h=>low _ h),
    (Optimum.upper nn ok.2).trans hi⟩
#print axioms explicit_general_tight_log2
end ExplicitCNF.Release

namespace ExplicitCNF.Release
open Phase3.DensityRate ExactWidth
/-- The lower bound applies when only powers of our deterministic blocks
need covers, even with block-dependent polynomial overhead. The attainable
upper bound and the infimum inequalities concern the full signed model. -/
theorem explicit_density_tight_log2 (d : ℕ) :
    ∃ a b δ : ℝ, 0<a ∧ 0<b ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      let k := d+2
      let L := (Real.logb 2 (1/ε)/ε)^(k-1)
      (∀ C : ℝ, FamilyFeasible d C ε → a*L≤C) ∧
      (∃ C : ℝ, C∈Optimum.feasible k ε ∧ C≤b*L) ∧
      a*L≤Optimum.density k ε ∧ Optimum.density k ε≤b*L := by
  let k:=d+2
  obtain ⟨f,η,fp,ηp,fl⟩ := family_density_lower d
  obtain ⟨a,b,δ,ap,bp,dp,main⟩ := explicit_general_tight_log2 d
  let s:ℝ := (Real.log 2)^(k-1)
  have hs : 0<s := pow_pos (Real.log_pos (by norm_num)) _
  refine ⟨min (f*s) a,b,min 1 (min η δ),lt_min (mul_pos fp hs) ap,bp,
    lt_min zero_lt_one (lt_min ηp dp),?_⟩
  intro ε ep small
  dsimp only
  let L := (Real.logb 2 (1/ε)/ε)^(k-1)
  have e1 : ε≤1 := small.trans (min_le_left ..)
  have ln : 0≤L := by
    apply pow_nonneg
    apply div_nonneg _ ep.le
    exact Real.logb_nonneg (by norm_num) ((le_div_iff₀ ep).2 (by simpa using e1))
  have ismall := small.trans (min_le_right ..)
  obtain ⟨_,feas,lo,hi⟩ := main ε ep (ismall.trans (min_le_right ..))
  refine ⟨?_,feas,(mul_le_mul_of_nonneg_right (min_le_right ..) ln).trans lo,hi⟩
  intro C feasible
  have lf := fl C ε ep (ismall.trans (min_le_left ..)) feasible
  change f*Optimum.profile k ε≤C at lf
  have q : (f*s)*L≤C := by simpa only [Optimum.profile_base_two,mul_assoc,s,L] using lf
  exact (mul_le_mul_of_nonneg_right (min_le_left ..) ln).trans q
#print axioms explicit_density_tight_log2
end ExplicitCNF.Release
