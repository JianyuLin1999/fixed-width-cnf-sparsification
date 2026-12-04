import BlockOptions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Phase3.CoverRate
open Filter BlockOptions

/-- A cover may overlap. Each piece individually occupies at most (17/18)^t
    of all witness words. -/
theorem outputs {t M : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (S : Fin M → Finset (Word t A)) (cover : ∀ w, ∃ i, w ∈ S i)
    (one : ∀ i, ((S i).card:ℝ) ≤ ((17/18:ℝ)*Fintype.card A)^t) :
    (18/17:ℝ)^t ≤ M := by
  classical
  have eq : (Finset.univ.biUnion S) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    obtain ⟨i,hi⟩ := cover w
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hc := Finset.card_biUnion_le (s:=Finset.univ) (t:=S)
  rw [eq] at hc
  have words : Fintype.card A ^t ≤ ∑ i, (S i).card := by simpa [Word] using hc
  have rwords : (Fintype.card A:ℝ)^t ≤ ∑ i, ((S i).card:ℝ) := by exact_mod_cast words
  have b := rwords.trans (Finset.sum_le_sum (fun i _ => one i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow] at b
  have pos : 0 < (Fintype.card A:ℝ)^t := by exact pow_pos (by exact_mod_cast Fintype.card_pos) _
  have h : (1:ℝ) ≤ M*(17/18:ℝ)^t := by
    apply (le_of_mul_le_mul_right (a:=(Fintype.card A:ℝ)^t) _ pos)
    simpa [mul_assoc] using b
  have fixed : (18/17:ℝ) = (17/18:ℝ)⁻¹ := by norm_num
  rw [fixed, inv_pow]
  exact (inv_le_iff_one_le_mul₀ (pow_pos (by norm_num) t)).mpr (by simpa [mul_comm] using h)

/-- Any fixed polynomial prefactor is absorbed in the limit on the number of blocks. -/
theorem exponential_rate {a b C : ℝ} (p : ℕ) (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 < C)
    (bounds : ∀ᶠ t : ℕ in atTop, a^t ≤ C * ((t:ℝ)^p * b^t)) : a ≤ b := by
  by_contra! h
  have hb' : ‖b‖ < a := by rwa [Real.norm_eq_abs, abs_of_nonneg hb]
  have small := (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt p hb').bound
    (by positivity : 0 < (2*C)⁻¹)
  obtain ⟨t,upper,lower⟩ := (small.and bounds).exists
  change ‖(t:ℝ)^p * b^t‖ ≤ (2*C)⁻¹ * ‖a^t‖ at upper
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity)] at upper
  have half := lower.trans (mul_le_mul_of_nonneg_left upper hC.le)
  have cancel : C * ((2*C)⁻¹ * a^t) = (1/2:ℝ)*a^t := by field_simp
  rw [cancel] at half
  nlinarith only [half,pow_pos ha t]

/-- The exponent of the output bound times the number of variables in one
    block must dominate this fixed positive constant. -/
theorem epsilon {ε : ℝ} {h : ℕ} (hp : (18/17:ℝ) ≤ (2:ℝ)^(ε*(1+2*(h:ℝ)))) :
    Real.logb 2 (18/17) ≤ ε*(1+2*(h:ℝ)) := by
  have r := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<18/17) hp
  simpa only [Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] using r

/-- With h chosen within one of sqrt(2D), this is an explicit quadratic lower bound. -/
theorem quadratic {h D : ℕ} {ε c : ℝ} (hε : 0 < ε) (hh : (h:ℝ) ≤ Real.sqrt (2*D)+1)
    (rate : c ≤ ε*(1+2*(h:ℝ))) :
    (max 0 (c/ε-3))^2/8 ≤ (D:ℝ) := by
  have div : c/ε ≤ 1+2*(h:ℝ) := (div_le_iff₀ hε).2 (by linarith only [rate])
  have non := Real.sqrt_nonneg (2*(D:ℝ))
  have upper : max 0 (c/ε-3) ≤ 2*Real.sqrt (2*D) := max_le (by linarith) (by linarith)
  have sq := pow_le_pow_left₀ (le_max_left 0 _) upper 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at sq
  linarith

end Phase3.CoverRate
