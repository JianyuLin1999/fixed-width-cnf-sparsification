import ExactList

/-!
# Separating the entropy cost of selecting supports from the loss due to missing labels
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}


theorem discount {a b M z : ℝ} {j : ℕ} (ha : 0 ≤ a) (ha' : a ≤ Real.exp (-1))
    (hb : a^(4*k) ≤ b) (hm : 0 ≤ M)
    (h₁ : z ≤ (a*b)^j*M)
    (h₂ : j < r → z ≤ Real.exp (-((4*(k:ℝ)+1)*r))*M) :
    z ≤ Real.exp (-(r:ℝ))*b^j*M := by
  have hb' := (pow_nonneg ha _).trans hb
  by_cases hx : a^j ≤ Real.exp (-(r:ℝ))
  · rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx
      (pow_nonneg hb' _)) hm)
  have hh : j < r := by
    by_contra! h
    apply hx
    have ha₁ := ha'.trans (Real.exp_le_one_iff.mpr (by norm_num))
    refine (pow_le_pow_of_le_one ha ha₁ h).trans ((pow_le_pow_left₀ ha ha' _).trans ?_)
    rw [← Real.exp_nat_mul,mul_neg_one]
  have he : Real.exp (-(r:ℝ))^(4*k) ≤ b^j := by
    apply (pow_le_pow_left₀ (Real.exp_pos _).le (le_of_not_ge hx) _).trans
    rw [← pow_mul,mul_comm j,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg ha _) hb j
  refine (h₂ hh).trans (mul_le_mul_of_nonneg_right ?_ hm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

open Robust.Design
variable {l : ℕ}

def tilt (d : ℕ) := ((fieldSize d:ℝ)^4)⁻¹
def rate (d k : ℕ) := tilt d ^ (4*k-1)

theorem tilt_pos (d : ℕ) : 0 < tilt d := by
  unfold tilt
  have h := field_pos d
  positivity

theorem tilt_small (h : Shape k d w k) : tilt d ≤ Real.exp (-1) := by
  rw [tilt,Real.exp_neg]
  apply (inv_le_inv₀ (by have := field_pos d; positivity) (Real.exp_pos _)).mpr
  have he : (16:ℝ) ≤ fieldSize d := by exact_mod_cast h.big.1
  have hh := Real.exp_one_lt_d9
  exact (by linarith : Real.exp 1 ≤ fieldSize d).trans
    (le_self_pow₀ (by linarith) (by decide))

theorem precise (hk : 0 < k) (d : ℕ) :
    tilt d * rate d k = ((copies d k:ℝ)⁻¹)^2 := by
  rw [rate,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 4*k),tilt,copies,Nat.cast_pow,
    ← inv_pow,← inv_pow,← pow_mul,← pow_mul]
  congr 1
  ring

theorem square_rate (d k : ℕ) :
    ((copies d k:ℝ)⁻¹)^2 * choices d k = 1 := by
  have hh : choices d k = copies d k ^ 2 := by
    rw [choices,copies,← pow_mul]
    congr 1
    ring
  rw [hh,Nat.cast_pow,← mul_pow,inv_mul_cancel₀ (by exact_mod_cast (copies_pos d k).ne'),
    one_pow]

end
end Robust.Explicit
