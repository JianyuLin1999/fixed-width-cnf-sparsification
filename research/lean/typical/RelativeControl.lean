import EdgeControl

/-!
# Removing additive error on a positive range of deletion densities
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


theorem log_sandwich (he : 0 ≤ e) (he' : e ≤ 1/2) (ha : 0 ≤ a)
    (hp : 0 < p) (hl : p*(1-e) ≤ x) (hu : x ≤ p*(Real.exp a+e)) :
    0 < x ∧ |Real.log x - Real.log p| ≤ a+2*e := by
  have hm : 0 < 1-e := by linarith
  have hx := (mul_pos hp hm).trans_le hl
  have hr : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr ha
  have h := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ)/(1-e) by positivity)
  rw [Real.log_div (by norm_num) hm.ne',Real.log_one] at h
  have h₁ : (1:ℝ)/(1-e) ≤ 1+2*e := (div_le_iff₀ hm).mpr (by nlinarith)
  have h₂ := Real.log_le_log (mul_pos hp hm) hl
  rw [Real.log_mul hp.ne' hm.ne'] at h₂
  have h₃ : x ≤ p*(Real.exp a*(1+e)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by nlinarith) hp.le)
  have h₄ := Real.log_le_log hx h₃
  rw [Real.log_mul hp.ne' (by positivity),Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp] at h₄
  have h₅ := Real.log_le_sub_one_of_pos (show 0 < 1+e by positivity)
  exact ⟨hx,abs_le.mpr (by constructor <;> linarith)⟩

theorem price_floor (hr : 0 ≤ R) (hj : (j:ℝ) ≤ 2*R)
    (hp : 0 ≤ p) (hu : p*j ≤ 1/2) (hc : 8*(p*j) ≤ c) :
    price c R ≤ envelope 1 p j * price (c/2) R := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (envelope_floor hp hu) (price_pos _ _).le)
  rw [price,price,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc hr,
    mul_le_mul_of_nonneg_left hj (show 0 ≤ p*j by positivity)]

theorem price_log (hr : 0 ≤ R) (hj : (j:ℝ) ≤ 2*R)
    (hp : 0 ≤ p) (hu : p*j ≤ 1/2) (hc : 8*(p*j) ≤ c) (he : price (c/2) R ≤ 1/2)
    (ha : 0 ≤ a)
    (hl : envelope 1 p j - price c R ≤ x) (hv : x ≤ Real.exp a*envelope 1 p j + price c R) :
    0 < x ∧ |Real.log x - Real.log (envelope 1 p j)| ≤ a+2*price (c/2) R := by
  have hz := (Real.exp_pos _).trans_le (envelope_floor hp hu)
  have hd := price_floor hr hj hp hu hc
  exact log_sandwich (price_pos _ _).le he ha hz (by linarith only [hd,hl]) (by
    linarith only [hd,hv])

end
end Typical.Survival
