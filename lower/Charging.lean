import Mathlib.Tactic

/-! Finite double counting for a marked-last block exposure. -/
namespace ExactSparsification.Charging
open Finset
variable {Ω I E : Type*}

/-- An indicator of a decidable event, as a real number. -/
noncomputable def hit (P : Prop) : ℝ := by classical exact if P then 1 else 0

/-- Sum of finite event weights after interchanging the two finite indices. -/
theorem marginal_sum (W : Finset Ω) (J : Finset I) (w : Ω → ℝ)
    (f : Ω → I → ℝ) :
    (∑ ω ∈ W, w ω * ∑ i ∈ J, f ω i) =
        ∑ i ∈ J, ∑ ω ∈ W, w ω * f ω i := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Distinct omitted edges are indexed in each block by a finite set D i.
On a marked block, every counted exposure witnesses a distinct blocked edge.
A nongood marked block can expose at most T/24 of them. The single-edge
exposure hypothesis concerns finite joint weights, with no independence
assumption in this theorem. The marginal law of each marked position and
the expected number of good positions are stated in terms of individual
events, so the expectations are derived by finite double counting. -/
theorem expected_good
    (W : Finset Ω) (J : Finset I) (D : I → Finset E)
    (w : Ω → ℝ) (T p : ℝ) (mark good : Ω → I → Prop) (seen : Ω → I → E → Prop)
    (nonneg : ∀ ω ∈ W, 0 ≤ w ω) (hT : 0 < T) (hp : 0 ≤ p)
    (missing : (J.card : ℝ) * T / 4 ≤ ∑ i ∈ J, ((D i).card : ℝ))
    (budget : ∀ i ∈ J, ((D i).card : ℝ) ≤ T)
    (mark_mass : ∀ i ∈ J, ∑ ω ∈ W, w ω * hit (mark ω i) = p)
    (witness : ∀ i ∈ J, ∀ e ∈ D i,
      p / 2 ≤ ∑ ω ∈ W, w ω * hit (mark ω i ∧ seen ω i e))
    (nongood : ∀ ω ∈ W, ∀ i ∈ J, mark ω i → ¬ good ω i →
      (∑ e ∈ D i, hit (seen ω i e)) ≤ T / 24) :
    p * J.card / 12 ≤ ∑ ω ∈ W, w ω * ∑ i ∈ J, hit (good ω i) := by
  classical
  let obs (ω : Ω) (i : I) := ∑ e ∈ D i, hit (mark ω i ∧ seen ω i e)
  have row : ∀ ω ∈ W, ∀ i ∈ J,
      obs ω i ≤ T * hit (good ω i) + T / 24 * hit (mark ω i) := by
    intro ω hω i hi
    by_cases hm : mark ω i
    · by_cases hg : good ω i
      · have one : ∀ e ∈ D i, hit (mark ω i ∧ seen ω i e) ≤ (1:ℝ) := by
          intro e he
          by_cases h : mark ω i ∧ seen ω i e <;> simp [hit, h]
        have s := sum_le_sum one
        simp only [sum_const, nsmul_eq_mul, mul_one] at s
        have b := budget i hi
        simpa [obs, hit, hg, hm] using
          (s.trans (show ((D i).card:ℝ) ≤ T + T/24 by linarith))
      · simpa [obs, hit, hm, hg] using nongood ω hω i hi hm hg
    · by_cases hg : good ω i <;> simp [obs, hit, hm, hg, hT.le]
  have total_low :
      (p/2) * (∑ i ∈ J, ((D i).card:ℝ)) ≤ ∑ ω ∈ W, w ω * ∑ i ∈ J, obs ω i := by
    rw [marginal_sum W J w obs, mul_sum]
    refine sum_le_sum (fun i hi => ?_)
    rw [show (∑ ω ∈ W, w ω * obs ω i) =
        ∑ e ∈ D i, ∑ ω ∈ W, w ω * hit (mark ω i ∧ seen ω i e) from
          marginal_sum W (D i) w (fun ω e => hit (mark ω i ∧ seen ω i e))]
    simpa [mul_comm] using sum_le_sum (witness i hi)
  have row_sum (ω : Ω) (hω : ω ∈ W) :
      (∑ i ∈ J, obs ω i) ≤ T * (∑ i ∈ J, hit (good ω i)) +
                          (T/24) * (∑ i ∈ J, hit (mark ω i)) := by
    simpa only [Finset.mul_sum, ← Finset.sum_add_distrib] using sum_le_sum (row ω hω)
  have total_high :
      (∑ ω ∈ W, w ω * ∑ i ∈ J, obs ω i) ≤
        T * (∑ ω ∈ W, w ω * ∑ i ∈ J, hit (good ω i)) +
        (T/24) * (∑ ω ∈ W, w ω * ∑ i ∈ J, hit (mark ω i)) := by
    calc _ ≤ ∑ ω ∈ W, w ω * (T * (∑ i ∈ J, hit (good ω i)) +
          (T/24) * (∑ i ∈ J, hit (mark ω i))) :=
            sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (row_sum ω hω) (nonneg ω hω))
         _ = _ := by
           simp only [mul_add, Finset.sum_add_distrib]
           congr 1 <;> rw [Finset.mul_sum W] <;> apply Finset.sum_congr rfl <;> intro ω hω <;> ring
  have marginal : (∑ ω ∈ W, w ω * ∑ i ∈ J, hit (mark ω i)) = (J.card:ℝ) * p := by
    rw [marginal_sum W J w (fun ω i => hit (mark ω i))]
    calc _ = ∑ _ ∈ J, p := sum_congr rfl (fun i hi => mark_mass i hi)
         _ = _ := by simp
  rw [marginal] at total_high
  have lo := (mul_le_mul_of_nonneg_left missing (show 0 ≤ p/2 by linarith)).trans (total_low.trans total_high)
  apply (le_of_mul_le_mul_left ?_ hT)
  linarith only [lo]
end ExactSparsification.Charging
