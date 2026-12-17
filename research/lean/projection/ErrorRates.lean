import ExactRates
import WitnessBook

/-!
# Error amplification from each starred slot
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


variable {β : ℝ} {t : ℕ}

theorem small_enough (hk : 0 < k) (hr : β*t*w ≤ 128*(k+1)*r) :
    constant k*β*t*w ≤ r := by
  have hp : 0 < (128:ℝ)*(k+1) := by positivity
  have hh := mul_le_mul_of_nonneg_left hr (speed_pos hk).le
  have he : speed k ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hz := mul_le_mul_of_nonneg_right he (mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) r))
  rw [constant]
  field_simp
  linarith only [hh,hz]

theorem copies_exp (h : Shape k d w k) :
    Real.exp (w:ℝ) ≤ copies d k := by
  have ha := h.dp
  have hb := h.kp
  refine (exp_upper w).trans ?_
  have he : 2^(2*w) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he.trans (Nat.le_self_pow (by omega : 8*k ≠ 0) (2^d))

theorem precision_le (h : Shape k d w k) (hr : β*t*w ≤ 128*(k+1)*r) :
    1/(copies d k:ℝ)^r ≤ precisionFee k t w β := by
  rw [precisionFee,Real.exp_neg,one_div]
  have ht := copies_pos d k
  apply (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mpr
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (copies_exp h) r)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (small_enough h.kp hr) (Nat.cast_nonneg _)

theorem recall_positive (k t w : ℕ) (β : ℝ) : 0 < recallFee k t w β := by
  unfold recallFee
  positivity

theorem precision_positive (k t w : ℕ) (β : ℝ) : 0 < precisionFee k t w β :=
  Real.exp_pos _

theorem compare_errors (hk : 0 < k) (hw : 1 ≤ w) (hb : 0 ≤ β) :
    precisionFee k t w β ≤ recallFee k t w β := by
  have hp := constant_pos hk
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  rw [precisionFee,recallFee]
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  exact Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right (by positivity) hw'))

theorem to_inaccurate [DecidableEq V] {S W : Finset V} {τ π τ' a : ℝ}
    (ha : 0 < a) (h₁ : τ' ≤ τ) (h₂ : 1/a ≤ π)
    (h : ((W ∩ S).card:ℝ) ≤ τ'*S.card + ((W \ S).card:ℝ) / a) :
    Inaccurate τ π S W := by
  have hp := (one_div_pos.mpr ha).le.trans h₂
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_)
  rw [div_eq_mul_one_div,mul_comm]
  exact mul_le_mul h₂ (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity) hp

end
end Robust.Explicit
