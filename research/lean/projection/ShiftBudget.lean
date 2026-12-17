import ShiftCost

/-!
# The power budget for selecting long supports
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


theorem rate_nonneg (d k : ℕ) : 0 ≤ rate d k := pow_nonneg (tilt_pos d).le _

theorem rate_one (h : Shape k d w k) : rate d k ≤ 1 :=
  pow_le_one₀ (tilt_pos _).le ((tilt_small h).trans (Real.exp_le_one_iff.mpr (by norm_num)))

theorem rate_large (h : Shape k d w k) : tilt d^(4*k) ≤ rate d k :=
  pow_le_pow_of_le_one (tilt_pos _).le
    ((tilt_small h).trans (Real.exp_le_one_iff.mpr (by norm_num))) (Nat.sub_le _ _)

theorem power_space (hk : 0 < k) :
    (16*k+2)*k ≤ 4*((4*k-1)*(k+1)) := by
  have he : 4*k-1+1 = 4*k := by omega
  nlinarith [congrArg (· * k) he]

theorem label_price (hk : 0 < k) (d : ℕ) :
    Fintype.card (Core k d (choices d k)) * rate d k^(k+1) ≤ 1 := by
  have h : Fintype.card (Core k d (choices d k)) ≤ fieldSize d ^ (4*((4*k-1)*(k+1))) := by
    apply (cores_le k d k).trans
    rw [height,← pow_mul]
    exact Nat.pow_le_pow_right (field_pos d) (power_space hk)
  rw [rate,tilt,← pow_mul,inv_pow,← pow_mul,← div_eq_mul_inv]
  have hp := field_pos d
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast h)

theorem price_ok (hk : 0 < k) {t N : ℕ} {β : ℝ} (hb : 0 ≤ β)
    (h : (N:ℝ) ≤ (1-β)*t*Fintype.card (Core k d (choices d k))) (hr : 2*t ≤ r) :
    N * rate d k^(k+1) ≤ r/2 := by
  have hh : (N:ℝ) ≤ t * (Fintype.card (Core k d (choices d k)):ℝ) := by
    apply h.trans
    linarith only [mul_nonneg (mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) t))
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Core k d (choices d k))))]
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg (rate_nonneg _ _) _)).trans
  rw [mul_assoc]
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (label_price hk d)).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact_mod_cast hr

theorem ample_weight (h : Shape k d w k) :
    (copies d k:ℝ) ≤ choices d k * floorMass k := by
  have hk := h.kp
  have h₁ := h.big.2.2.2
  have h₂ : 2^k ≤ fieldSize d := by
    have hh := h.dp
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hs : k*2^k ≤ copies d k :=
    (Nat.mul_le_mul h₁ h₂).trans (by
      rw [← sq]; exact Nat.pow_le_pow_right (field_pos _) (by omega))
  rw [floorMass,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hh := Nat.mul_le_mul_left (copies d k) hs
  have he : choices d k = copies d k * copies d k := by
    rw [choices,copies,← pow_add]
    congr 1
    ring
  rw [he]
  exact_mod_cast hh

end
end Robust.Explicit
