import MomentBound
import Rows

/-!
# Simultaneous control of counts and of the upper tail of prefix weights
-/
namespace Typical.Moments
open Finset Extensions Signal Trials
open scoped Classical
noncomputable section
variable {n k i t b : ℕ} {W δ : ℝ}

theorem factorial_lower (hn : 0 < n) (ht : t ≤ n) (hd : (t:ℝ)^2 ≤ δ * n) :
    (1-δ)*(n:ℝ)^t ≤ (t.factorial:ℝ) * n.choose t := by
  have h : (t:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ht)
  have hl : 1-δ ≤ (1-(t:ℝ)/n)^t := by
    rw [sub_eq_add_neg 1 ((t:ℝ)/n)]
    apply le_trans _ (one_add_mul_le_pow (by linarith) t)
    have ha : (t:ℝ)*((t:ℝ)/n) ≤ δ := by
      rw [← mul_div_assoc,← sq,div_le_iff₀ (by positivity)]
      exact hd
    linarith
  have hc : (1-(t:ℝ)/n)*(n:ℝ) ≤ ((n+1-t:ℕ):ℝ) := by
    rw [sub_mul,div_mul_cancel₀ _ (by positivity),one_mul,Nat.cast_sub (by omega)]
    push_cast
    linarith
  apply (mul_le_mul_of_nonneg_right hl (show 0 ≤ (n:ℝ)^t by positivity)).trans
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg _)) hc _).trans
  exact_mod_cast (Nat.pow_sub_le_descFactorial n t).trans_eq (Nat.descFactorial_eq_factorial_mul_choose n t)

theorem expected_lower (hk : 0 < k) (hn : 0 < n) (ht : t ≤ n) (hd : (t:ℝ)^2 ≤ δ*n) :
    (1-δ) * ideal n k 0 t ≤ expected n k t := by
  rw [ideal,volume_root hk,expected]
  have hf := fact_pos t
  field_simp
  linarith [factorial_lower hn ht hd]

theorem variance (hk : 0 < k) (hs : Sparse n k 0 t 2 W δ) (hd : δ ≤ 1)
    (ht : t ≤ n) (hδ : (t:ℝ)^2 ≤ δ*n) :
    ∑ H : Graph n k, (((layer t H).card:ℝ) - ideal n k 0 t)^2 ≤
      space n k * (5*δ*ideal n k 0 t ^ 2) := by
  have hn := (space_pos n k).le
  have ha := (ideal_pos hs.size k 0 t).le
  have hu := unforced hk hs
  have hl := mul_le_mul_of_nonneg_left (expected_lower hk hs.size ht hδ) hn
  have he : ((univ : Finset (Graph n k)).card:ℝ) = space n k := by
    simp [Graph,space]
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,first_moment,sum_const,
    nsmul_eq_mul,he]
  have hδ' : δ^2 ≤ δ := by nlinarith [hs.err]
  linarith [mul_le_mul_of_nonneg_right hl ha,
    mul_le_mul_of_nonneg_right hδ' (mul_nonneg hn (sq_nonneg (ideal n k 0 t)))]

def Plentiful (t : ℕ) (H : Graph n k) : Prop :=
  ideal n k 0 t ≤ 2*((layer t H).card:ℝ)

theorem plentiful_bound (hk : 0 < k) (hs : Sparse n k 0 t 2 W δ) (hd : δ ≤ 1)
    (ht : t ≤ n) (hδ : (t:ℝ)^2 ≤ δ*n) :
    prob (fails (Plentiful t : Graph n k → Prop)) ≤ 20*δ := by
  let A := ideal n k 0 t
  have ha : 0 < A := ideal_pos hs.size _ _ _
  have hh (H) (hH : H ∈ fails (Plentiful t : Graph n k → Prop)) :
      (A/2)^2 ≤ (((layer t H).card:ℝ) - A)^2 := by
    have h : ¬ A ≤ 2*((layer t H).card:ℝ) := mem_fails.mp hH
    rw [show (((layer t H).card:ℝ)-A)^2 = (A-((layer t H).card:ℝ))^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hu := markov _ (fun H : Graph n k => (((layer t H).card:ℝ) - A)^2)
    (fun _ => sq_nonneg _) hh
  apply le_of_mul_le_mul_right _ (show 0 < (A/2)^2 by positivity)
  apply hu.trans
  apply (div_le_iff₀ (space_pos n k)).mpr
  exact (variance hk hs hd ht hδ).trans_eq (by unfold A; ring)

def Light (i t b : ℕ) (δ : ℝ) (H : Graph n k) : Prop :=
  δ * powerSum H i t b ≤ ideal n k 0 i * ((1+δ)*ideal n k i t)^b

theorem light_bound (hk : 0 < k) (hs : Sparse n k i t b W δ) :
    prob (fails (Light i t b δ : Graph n k → Prop)) ≤ δ := by
  let A := ideal n k 0 i * ((1+δ)*ideal n k i t)^b
  have hd := hs.err
  have ha : 0 < A := mul_pos (ideal_pos hs.size _ _ _) (pow_pos
    (mul_pos (by positivity) (ideal_pos hs.size _ _ _)) _)
  have hh (H) (hH : H ∈ fails (Light i t b δ : Graph n k → Prop)) :
      A ≤ δ * powerSum H i t b := (not_le.mp (mem_fails.mp hH : ¬ Light i t b δ H)).le
  have hu := markov _ (fun H : Graph n k => δ * powerSum H i t b)
    (fun _ => mul_nonneg hd (sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)) hh
  apply le_of_mul_le_mul_right _ ha
  apply hu.trans
  rw [← mul_sum]
  apply (div_le_iff₀ (space_pos n k)).mpr
  exact (mul_le_mul_of_nonneg_left (power_sum_moment hk hs) hd).trans_eq (by unfold A; ring)

end
end Typical.Moments
