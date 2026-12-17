import RowsLimit

/-!
# Ideal volumes and their multiplicative identities

The ordered volume ignores collisions, which will only be used in
the upper direction. The unordered version carries the factorial.
-/
namespace Typical.Extensions
open Finset Induced Filter Signal
open scoped Classical
noncomputable section
variable {k n i b p t : ℕ}

def volume (n k i t : ℕ) : ℝ :=
  (n:ℝ)^t / 2^((i+t).choose k - i.choose k)

def ideal (n k i t : ℕ) : ℝ := volume n k i t / t.factorial

def target (n k i b t : ℕ) : ℝ := ideal n k b t ^ 2 / ideal n k i t

theorem volume_pos (hn : 0 < n) (k i t : ℕ) : 0 < volume n k i t := by
  unfold volume
  positivity

theorem fact_pos (t : ℕ) : (0:ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem ideal_pos (hn : 0 < n) (k i t : ℕ) : 0 < ideal n k i t :=
  div_pos (volume_pos hn _ _ _) (fact_pos _)

theorem target_pos (hn : 0 < n) (k i b t : ℕ) : 0 < target n k i b t :=
  div_pos (pow_pos (ideal_pos hn _ _ _) _) (ideal_pos hn _ _ _)

@[simp] theorem volume_zero (n k i : ℕ) : volume n k i 0 = 1 := by simp [volume]
@[simp] theorem ideal_zero (n k i : ℕ) : ideal n k i 0 = 1 := by simp [ideal]
@[simp] theorem target_zero (n k i b : ℕ) : target n k i b 0 = 1 := by simp [target]

theorem target_self (hn : 0 < n) (k i t : ℕ) : target n k i i t = ideal n k i t := by
  rw [target,sq,mul_div_cancel_right₀ _ (ideal_pos hn _ _ _).ne']

theorem volume_root (hk : 0 < k) (n t : ℕ) :
    volume n k 0 t = (n:ℝ)^t / 2^(t.choose k) := by
  simp [volume,Nat.choose_eq_zero_of_lt hk]

theorem volume_one (hk : 0 < k) (n i : ℕ) : volume n k i 1 = loss n k i := by
  rw [volume,pow_one,Nat.choose_succ_left _ _ hk,Nat.add_sub_cancel,loss]

theorem volume_add (n k i p t : ℕ) :
    volume n k i (p+t) = volume n k i p * volume n k (i+p) t := by
  have h : (i+(p+t)).choose k - i.choose k =
      ((i+p).choose k - i.choose k) + ((i+p+t).choose k - (i+p).choose k) := by
    rw [← Nat.add_assoc]
    have h₁ := Nat.choose_le_choose k (show i ≤ i+p by omega)
    have h₂ := Nat.choose_le_choose k (show i+p ≤ i+p+t by omega)
    omega
  rw [volume,volume,volume,h,pow_add,pow_add,mul_div_mul_comm]

theorem volume_step (hk : 0 < k) (n i t : ℕ) :
    volume n k i (t+1) = loss n k i * volume n k (i+1) t := by
  rw [Nat.add_comm t 1,volume_add,volume_one hk]

theorem ideal_step (hk : 0 < k) (n i t : ℕ) :
    ((t:ℝ)+1) * ideal n k i (t+1) = loss n k i * ideal n k (i+1) t := by
  rw [ideal,ideal,volume_step hk,Nat.factorial_succ]
  push_cast
  have hf := fact_pos t
  field_simp

theorem target_step (hk : 0 < k) (hn : 0 < n) (hi : i ≤ b) (t : ℕ) :
    ((t:ℝ)+1) * target n k i b (t+1) =
      mean n k i b * target n k (i+1) (b+1) t := by
  rw [target,target,joint_mean hn hi]
  have he : 0 < (t:ℝ)+1 := by positivity
  have hc (j : ℕ) := (eq_div_iff he.ne').mpr
    (show ideal n k j (t+1) * ((t:ℝ)+1) = loss n k j * ideal n k (j+1) t from
      (mul_comm _ _).trans (ideal_step hk _ _ _))
  rw [hc i,hc b]
  have h₀ := ideal_pos hn k (i+1) t
  have h₁ := loss_pos hn k i
  field_simp

def ratio (n k i p : ℕ) : ℝ := loss n k (i+p) / loss n k i

theorem ratio_pos (hn : 0 < n) (k i p : ℕ) : 0 < ratio n k i p :=
  div_pos (loss_pos hn _ _) (loss_pos hn _ _)

theorem ratio_le (hn : 0 < n) (k i p : ℕ) : ratio n k i p ≤ 1 :=
  (div_le_one (loss_pos hn _ _)).mpr (loss_anti n k (Nat.le_add_right i p))

theorem ideal_next (hk : 0 < k) (hn : 0 < n) (i p : ℕ) :
    ideal n k (i+1) p = ratio n k i p * ideal n k i p := by
  have hg := volume_step hk n i p
  rw [volume_add n k i p 1,volume_one hk] at hg
  rw [ideal,ideal,ratio]
  have hs := loss_pos hn k i
  have hp := fact_pos p
  field_simp
  linarith

theorem target_neighbors (hk : 0 < k) (hn : 0 < n) (i p : ℕ) :
    target n k i (i+1) p = ratio n k i p ^ 2 * ideal n k i p := by
  rw [target,ideal_next hk hn,mul_pow,← mul_div_assoc',sq (ideal n k i p),
    mul_div_cancel_right₀ _ (ideal_pos hn _ _ _).ne']

end
end Typical.Extensions
