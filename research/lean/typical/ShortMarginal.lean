import RootVariance

/-!
# Short prefixes have small total variation error even for a host-dependent test
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Trials

def varSum (H : Graph n 2) (i t : ℕ) :=
  ∑ X ∈ layer i H, |((grows H X t).card:ℝ) - ideal n 2 i t|

def Close (i t : ℕ) (e : ℝ) (H : Graph n 2) :=
  varSum H i t ≤ e * ideal n 2 0 i * ideal n 2 i t

theorem tv_cost (H : Graph n 2) (i t : ℕ) (e : ℝ) :
    (2*e^2*ideal n 2 i t)*varSum H i t ≤
      deviation H i t+((layer i H).card:ℝ)*(e^4*ideal n 2 i t^2) := by
  rw [varSum,deviation,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro X _
  let w := ((grows H X t).card:ℝ)-ideal n 2 i t
  have h := sq_nonneg (|w|-e^2*ideal n 2 i t)
  rw [sub_sq,sq_abs] at h
  change 2*e^2*_*|w| ≤ w^2+_
  linarith

theorem tv_total (he : 0 < e) (hs : Sparse n 2 i t 2 W (e^4))
    (he' : e ≤ 1) (ht : i+t ≤ n) (hd : (↑(i+t:ℕ):ℝ)^2 ≤ e^4*n) :
    ∑ H : Graph n 2, varSum H i t ≤
      space n 2 * (3*e^2*ideal n 2 0 i * ideal n 2 i t) := by
  have hp := (space_pos n 2).le
  have hy := ideal_pos hs.size 2 i t
  have hh := sum_le_sum (s:=univ) (fun H _ => tv_cost (n:=n) H i t e)
  rw [← mul_sum,sum_add_distrib,← sum_mul,first_moment] at hh
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (expected_le (by decide : 0 < 2) n i) hp) (show 0 ≤ e^4*ideal n 2 i t^2 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*e^2*ideal n 2 i t by positivity)
  apply hh.trans
  apply (add_le_add (dev_bound hs (pow_le_one₀ he.le he') ht hd) hc).trans_eq
  ring

theorem tv_probability (he : 0 < e) (hs : Sparse n 2 i t 2 W (e^4))
    (he' : e ≤ 1) (ht : i+t ≤ n) (hd : (↑(i+t:ℕ):ℝ)^2 ≤ e^4*n) :
    prob (fails (Close i t e : Graph n 2 → Prop)) ≤ 3*e := by
  have hh := markov (fails (Close i t e : Graph n 2 → Prop)) (fun H => varSum H i t)
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun H hm => (not_le.mp (show ¬varSum H i t ≤ e*ideal n 2 0 i*ideal n 2 i t
      from mem_fails.mp hm)).le)
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos he (ideal_pos hs.size 2 0 i))
    (ideal_pos hs.size 2 i t))
  apply hh.trans
  apply (div_le_iff₀ (space_pos n 2)).mpr
  exact (tv_total he hs he' ht hd).trans_eq (by ring)

end
end Typical.Survival
