import BadCounts

/-!
# A bit budget for all damaged local records
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

variable {s H V b U n : ℕ}

def excess (b H k : ℕ) := b*H + H + b*H + (k+1) + b*k
def loss (w : ℕ) := 2*(w^2+w)

theorem pow_floor (hl : 0 < l) (n : ℕ) : 2^((l-1)*n) ≤ (2^l-1)^n := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have hh : l = l-1+1 := by omega
  conv => rhs; rw [hh,pow_succ]
  have : 0 < 2^(l-1) := by positivity
  omega

theorem clipped (hb : excess b H k + 1 + loss w + H ≤ l) (hh : 1 ≤ H)
    (hs : s ≤ 2^b) (hv : V ≤ 2^b) (hg : g+1 ≤ 2^b) (hn : n ≤ H) :
    (s^H * (H * (2^l)^(H-1) * (g+1)^n) + (k+1)*V^k)*2^loss w ≤ (2^l-1)^H := by
  have hl : 0 < l := by omega
  have hu := Nat.pow_le_pow_left hs H
  have hg' := (Nat.pow_le_pow_left hg n).trans (Nat.pow_le_pow_right (by positivity) hn)
  have h₁ := Nat.mul_le_mul hu (Nat.mul_le_mul (Nat.mul_le_mul_right ((2^l)^(H-1)) (Nat.lt_two_pow_self (n:=H)).le) hg')
  have h₂ := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=k+1)).le (Nat.pow_le_pow_left hv k)
  have he : l*(H-1) + excess b H k + 1 + loss w ≤ (l-1)*H := by
    rw [Nat.mul_sub_left_distrib,Nat.sub_mul,Nat.mul_one,Nat.one_mul]
    have := Nat.le_mul_of_pos_right l hh
    omega
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add h₁ h₂)) (le_trans ?_ (pow_floor hl _))
  repeat rw [← pow_mul]
  repeat rw [← pow_add]
  have h₁' : b*H+(H+l*(H-1)+b*H) ≤ l*(H-1)+excess b H k := by unfold excess; omega
  have h₂' : k+1+b*k ≤ l*(H-1)+excess b H k := by unfold excess; omega
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.pow_le_pow_right (by decide : 0 < 2) h₁') (Nat.pow_le_pow_right (by decide : 0 < 2) h₂'))) ?_
  rw [← Nat.mul_two,← pow_succ,← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

theorem exp_upper (n : ℕ) : Real.exp n ≤ (2:ℝ)^(2*n) := by
  rw [pow_mul,← mul_one (n:ℝ),Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Real.exp_one_lt_d9]

theorem from_bits {A B : ℕ} (h : A * 2^loss w ≤ B) :
    (A:ℝ) ≤ B * damage w := by
  have ht := exp_upper (w^2+w)
  push_cast at ht
  rw [damage,show -(w:ℝ)^2-w = -((w:ℝ)^2+w) by ring,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ A)).trans ?_
  exact_mod_cast h

end
end Robust.Design
