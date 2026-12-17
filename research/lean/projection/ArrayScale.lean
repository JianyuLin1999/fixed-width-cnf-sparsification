import TupleDeviation

/-!
# Dimension needed for an exponentially small error in the base
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {d r q : ℕ}

def diagonal (r d : ℕ) : Finset (Address r d) :=
  Fintype.piFinset fun _ => Flagship.Dual.diag d

def rank (r q : ℕ) := (r+1)*(q+1)
def reserve (r q : ℕ) : ℝ := 2^rank r q
def tolerance (r d q : ℕ) := size (Address r d) / reserve r q ^ 2

theorem diagonal_bound (hd : 1 ≤ d) (r : ℕ) :
    size (Address r d) ≤ 4^r * (diagonal r d).card := by
  simp only [size,Address,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Flagship.Dual.card_Row,diagonal,Fintype.card_piFinset,prod_const,card_univ]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (Flagship.Dual.diag_size hd) _

theorem diagonal_pos (hd : 1 ≤ d) (r : ℕ) : 0 < ((diagonal r d).card:ℝ) := by
  by_contra! h
  exact (size_pos (Address r d)).not_ge ((diagonal_bound hd r).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))

theorem reserve_pos (r q : ℕ) : 0 < reserve r q := by unfold reserve; positivity

theorem tolerance_pos (r d q : ℕ) : 0 < tolerance r d q :=
  div_pos (size_pos _) (pow_pos (reserve_pos _ _) _)

theorem reserves (hd : 18*rank r q ≤ d) :
    9 ≤ (1 / reserve r q ^ 7)^2 * Flagship.Dual.size d := by
  have hn := reserve_pos r q
  have h₁ : 2 ≤ reserve r q := by
    simpa only [pow_one,reserve] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ rank r q by unfold rank; exact Nat.mul_pos (by omega) (by omega))
  have h₂ : reserve r q ^ 18 ≤ Flagship.Dual.size d := by
    rw [reserve,← pow_mul,Nat.mul_comm,Flagship.Dual.size]
    exact pow_le_pow_right₀ (by norm_num) hd
  have h₃ : 9 ≤ reserve r q ^ 4 := by
    exact le_trans (by norm_num : (9:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) h₁ 4)
  have ht : 9 * reserve r q ^ 14 ≤ Flagship.Dual.size d := by
    refine le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity)) ?_
    rwa [← pow_add]
  field_simp
  linarith only [ht]

theorem mix_array (hd : 18*rank r q ≤ d) :
    Jumbled (compatible (r:=r) (d:=d)) (4^r) (tolerance r d q) := by
  have h := reserve_pos r q
  have hu : (8:ℝ)^r ≤ reserve r q ^ 3 := by
    rw [reserve,← pow_mul,Nat.mul_comm,show (8:ℝ) = 2^3 by norm_num,← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 3 ?_)
    unfold rank
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have ht := product_mixed (by positivity) (reserves hd) r
  have he : product (d:=d) (r:=r) = kernel compatible (4^r) :=
    funext fun x => funext fun y => product_value x y
  rw [he] at ht
  apply from_cut ht
  rw [tolerance,div_pow]
  have hn := size_pos (Address r d)
  field_simp
  exact hu

theorem margin_small (hd : 1 ≤ d) (q r : ℕ) :
    margin (4^r) (tolerance r d q) q ≤ (1/(2:ℝ)^q)*(diagonal r d).card := by
  have hr := reserve_pos r q
  have h₁ : (2*(4:ℝ)^r)^q * 2^q * 4^r ≤ reserve r q ^2 := by
    rw [← mul_pow,show (2*(4:ℝ)^r)*2=4^(r+1) by ring,← pow_mul,← pow_add,
      reserve,← pow_mul,show (4:ℝ)=2^2 by norm_num,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    unfold rank
    nlinarith
  rw [margin,tolerance]
  have ht := diagonal_bound hd r
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (diagonal r d).card),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2*(4:ℝ)^r)^q * 2^q)]

end
end Robust.Mixing
