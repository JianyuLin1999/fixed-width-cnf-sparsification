import IncidenceLaw

/-!
# Exponential moments for rectangular incidence counts
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E] {q s b : ℝ}

def intensity (q : ℝ) := 1-Real.exp (-q)

theorem intensity_nn (hq : 0 ≤ q) : 0 ≤ intensity q :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq))

theorem intensity_lt (q : ℝ) : intensity q < 1 := sub_lt_self _ (Real.exp_pos _)

theorem intensity_le (q : ℝ) : intensity q ≤ q := by
  unfold intensity
  linarith only [Real.add_one_le_exp (-q)]

theorem intensity_ge (hq : 0 ≤ q) : q*(1-q) ≤ intensity q := by
  have h : 1+q ≤ Real.exp q := by simpa [add_comm] using Real.add_one_le_exp q
  have h₁ := mul_le_mul_of_nonneg_left h (Real.exp_pos (-q)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (intensity_le q) hq
  unfold intensity at *
  linarith only [h₁,h₂]

theorem exp_moment (D : Finset E) (hq : 0 ≤ q) (s : ℝ) :
    ∑ H : Finset E, source q H * Real.exp (s*(H ∩ D).card) ≤
      Real.exp (intensity q*(Real.exp s-1)*D.card) := by
  have h (H : Finset E) : Real.exp (s*(H ∩ D).card) = Real.exp s ^ (H ∩ D).card := by
    rw [mul_comm,Real.exp_nat_mul]
  simp_rw [h]
  rw [generating,mul_comm _ (D.card:ℝ),Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · exact add_nonneg (Real.exp_pos _).le (mul_nonneg (intensity_nn hq) (Real.exp_pos _).le)
  apply le_trans _ (Real.add_one_le_exp _)
  unfold intensity
  exact le_of_eq (by ring)

theorem deviate (D : Finset E) (hq : 0 ≤ q) (I : Finset (Finset E))
    (h : ∀ H ∈ I, s*b ≤ s*(H ∩ D).card) :
    mass (source q) I ≤ Real.exp (intensity q*(Real.exp s-1)*D.card - s*b) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact (markov (source_nn hq) (fun _ _ => (Real.exp_pos _).le)
    (subset_univ I) (fun H hH => Real.exp_le_exp.mpr (h H hH))).trans (exp_moment D hq s)

theorem upper_tail (D : Finset E) (hq : 0 ≤ q) (hs : 0 ≤ s) (b : ℝ) :
    mass (source q) (univ.filter fun H => b ≤ ((H ∩ D).card:ℝ)) ≤
      Real.exp (q*Real.exp s*D.card - s*b) := by
  apply (deviate (b:=b) D hq _
    (fun H he => mul_le_mul_of_nonneg_left (mem_filter.mp he).2 hs)).trans
  rw [Real.exp_le_exp]
  exact sub_le_sub (by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (intensity_le q) (sub_le_self _ zero_le_one)
      (sub_nonneg.mpr (Real.one_le_exp hs)) hq) le_rfl

theorem lower_tail (D : Finset E) (hq : 0 ≤ q) (hs : 0 ≤ s) (b : ℝ) :
    mass (source q) (univ.filter fun H => ((H ∩ D).card:ℝ) < b) ≤
      Real.exp (s*b - intensity q*intensity s*D.card) := by
  apply (deviate (s:=-s) (b:=b) D hq _ (fun H he =>
    mul_le_mul_of_nonpos_left (mem_filter.mp he).2.le (neg_nonpos.mpr hs))).trans
  rw [Real.exp_le_exp]
  unfold intensity
  exact le_of_eq (by ring)

end
end Robust
