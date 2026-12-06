import SpectralBridge
import RootProduct
import Mathlib.RingTheory.Polynomial.Basic

/-! Specialize the counting-measure sampler bound to all coefficient vectors
over a prime field. The root-count argument is Datta--Johnsen, Theorem 2.1. -/
namespace ExplicitSpectrum
open Finset Polynomial
open scoped BigOperators Classical
variable {p k : ℕ} [Fact p.Prime]
abbrev Coeff (p k : ℕ) := Fin k → ZMod p

noncomputable def dot (t v : Coeff p k) : ZMod p := ∑ i, t i * v i
noncomputable def freq (t : Coeff p k) : AddChar (Coeff p k) ℂ where
  toFun v := ZMod.stdAddChar (dot t v)
  map_zero_eq_one' := by simp [dot]
  map_add_eq_mul' v w := by simp [dot,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]

private lemma freq_inj : Function.Injective (freq (k:=k) (p:=p)) := by
  intro f g h
  funext i
  have e := DFunLike.congr_fun h (Pi.single i 1)
  apply ZMod.injective_stdAddChar at e
  simpa [dot,Pi.single_apply, mul_ite] using e

private lemma freq_surj : Function.Surjective (freq (k:=k) (p:=p)) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨freq_inj,AddChar.card_eq.symm⟩).surjective

noncomputable def functional (t : Coeff p k) : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  ∑ i, (t i) • Polynomial.lcoeff (ZMod p) (i:ℕ)

theorem functional_apply (t : Coeff p k) (g : (ZMod p)[X]) :
    functional t g = dot t (fun i => g.coeff i) := by
  simp [functional,dot,LinearMap.sum_apply, Polynomial.lcoeff_apply]
private theorem monomial_detect (t : Coeff p k) (i : Fin k) :
    functional t (X^(i:ℕ)) = t i := by
  rw [functional_apply]
  simp [dot, Polynomial.coeff_X_pow, mul_ite, Fin.val_inj]

noncomputable def rootDirection (p k : ℕ) [Fact p.Prime] (I : Finset (ZMod p)) : Coeff p k :=
  fun i => (RootProduct.rootProd I).coeff (i:ℕ)

theorem root_annihilation (r : ℕ) (S : Finset (ZMod p)) (hs : 0 < S.card)
    (χ : AddChar (Coeff p (r+2)) ℂ) (hχ : χ ≠ 0) :
    (S.card : ℝ) * ((S.powersetCard (r+1)).filter (fun I =>
       χ (rootDirection p (r+2) I)=1)).card ≤ ((S.card.choose (r+1) : ℕ):ℝ)*(r+1) := by
  classical
  obtain ⟨t,rfl⟩ := freq_surj χ
  have nz : t ≠ 0 := by
    intro ht
    subst t
    apply hχ
    ext v
    simp [freq,dot]
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have hL : RootProduct.detects (functional t) (r+1) :=
    ⟨(i:ℕ),by omega,by rwa [monomial_detect]⟩
  have filt : ((S.powersetCard (r+1)).filter (fun I =>
      freq t (rootDirection p (r+2) I)=1)) = RootProduct.killed (functional t) S (r+1) := by
    ext I
    simp only [RootProduct.killed,mem_filter]
    apply and_congr_right
    intro _
    change ZMod.stdAddChar (dot t _) = 1 ↔ functional t (RootProduct.rootProd I) = 0
    rw [← (ZMod.stdAddChar (N:=p)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff, functional_apply]
    rfl
  rw [filt]
  exact_mod_cast RootProduct.zero_fraction (functional t) S r hs hL

/-- Unconditional spectral mixing for prime-field root directions. D may be any
family of row events invariant under adding a scalar-one direction. -/
theorem poly_missed_count (r : ℕ) (S : Finset (ZMod p)) (hs : 0 < S.card)
    (D : Finset (ZMod p) → Finset (Coeff p (r+2)))
    (inv : ∀ I ∈ S.powersetCard (r+1), ∀ f,
      f+rootDirection p (r+2) I ∈ D I ↔ f ∈ D I)
    (U : Finset (Coeff p (r+2))) (miss : ∀ f ∈ U, ∀ I ∈ S.powersetCard (r+1), f ∉ D I) :
    (U.card : ℝ) * (∑ I ∈ S.powersetCard (r+1), ((D I).card : ℝ)) ≤
      (((S.card.choose (r+1) : ℕ) : ℝ)*(r+1)/S.card) * (Fintype.card (Coeff p (r+2)) : ℝ)^2 := by
  classical
  apply missed_count _ _ _ (by positivity) _ D inv U miss
  intro χ hχ
  apply (le_div_iff₀ (by exact_mod_cast hs)).mpr
  simpa only [mul_comm _ (S.card:ℝ)] using root_annihilation r S hs χ hχ

end ExplicitSpectrum
