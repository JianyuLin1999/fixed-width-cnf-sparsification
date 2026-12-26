import PeakAvoid

/-!
# One coordinate of a weighted edge

The miss probability of a unit edge is the comparison curve. Using a
larger normalizing factor also works, provided each price is at least one.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}


def miss (t : ℝ) (k : ℕ) := 1 - (1 - exp (-t))^k

theorem miss_zero (t : ℝ) : miss t 0 = 0 := by simp [miss]

theorem miss_succ (t : ℝ) (k : ℕ) :
    miss t (k+1) = exp (-t) + (1-exp (-t))*miss t k := by
  unfold miss
  rw [pow_succ]
  ring

theorem miss_mono (ht : 0 ≤ t) (hk : k ≤ r) : miss t k ≤ miss t r :=
  sub_le_sub_left (pow_le_pow_of_le_one
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    (sub_le_self _ (exp_nonneg _)) hk) _

theorem miss_nonneg (ht : 0 ≤ t) (k : ℕ) : 0 ≤ miss t k :=
  (miss_zero t).symm.le.trans (miss_mono ht (Nat.zero_le k))

theorem miss_pos (ht : 0 ≤ t) (hr : 1 ≤ r) : 0 < miss t r := by
  apply lt_of_lt_of_le _ (miss_mono ht hr)
  simpa [miss] using exp_pos (-t)

theorem miss_unit (ht : 0 ≤ t) (k : ℕ) : miss t k ≤ 1 :=
  sub_le_self _ (pow_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))) _)

theorem chord {x b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    exp (b*x) ≤ b*exp x + (1-b) := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ (0:ℝ)) hb
    (sub_nonneg.mpr hu) (by ring)
  simpa only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] using h

theorem log_lower (ht : 0 ≤ t) (hq : miss t (k+1) ≤ q) :
    (1-miss t k)*(-t) ≤ log q := by
  have hp : 0 < q := (miss_pos ht (Nat.succ_pos k)).trans_le hq
  rw [←exp_le_exp,exp_log hp]
  refine (chord (sub_nonneg.mpr (miss_unit ht k))
    (sub_le_self _ (miss_nonneg ht k))).trans (le_trans ?_ hq)
  rw [miss_succ]
  exact le_of_eq (by ring)

/-- Conditioning on the absence of a site of price `a` reduces the
cover lower bound by at most `a`. Its presence shortens the edge by one. -/
theorem coordinate (ht : 0 ≤ t) (hq : miss t (k+1) ≤ q) (ha : 1 ≤ a) (T : ℝ) :
    exp (-(t*a)) * (q * exp (log q * (T-a))) +
      (1-exp (-(t*a))) * (miss t k * exp (log q * T)) ≤
        miss t (k+1) * exp (log q * T) := by
  have hp : 0 < q := (miss_pos ht (Nat.succ_pos k)).trans_le hq
  have he : exp (-(t*a)) * (q * exp (log q * (T-a))) =
      exp (-t) * exp (-(t+log q)*(a-1)) * exp (log q*T) := by
    nth_rw 1 [←exp_log hp]
    simp only [←exp_add]
    congr 1
    ring
  have h : exp (-(t+log q)*(a-1)) ≤ miss t k * exp (-(t*(a-1))) + (1-miss t k) := by
    refine le_trans ?_ (chord (miss_nonneg ht k) (miss_unit ht k))
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (log_lower ht hq) (sub_nonneg.mpr ha)]
  have h' : exp (-t) * exp (-(t*(a-1))) = exp (-(t*a)) := by
    rw [←exp_add]
    congr 1
    ring
  rw [he,miss_succ]
  calc
    _ ≤ exp (-t) * (miss t k * exp (-(t*(a-1))) + (1-miss t k)) * exp (log q*T) +
        (1-exp (-(t*a))) * (miss t k * exp (log q*T)) :=
      add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (exp_nonneg _)) (exp_nonneg _)) _
    _ = _ := by
      rw [←h']
      ring

end
end Flagship.Containers.Routing.Precision.Heavy
