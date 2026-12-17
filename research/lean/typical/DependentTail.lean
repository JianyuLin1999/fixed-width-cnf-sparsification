import DependentRows

/-!
# A finite exponential lower-tail estimate under the row condition
-/
namespace Typical.Dependent
open Finset Trials
open scoped Classical
noncomputable section
variable {E I : Type*} [Fintype E] [DecidableEq E] {t : ℝ} {A : Finset I}
variable (r : I → Finset E)

omit [Fintype E] in
theorem damp_min (ht : 0 ≤ t) (ht' : t ≤ 1/2) (A : Finset I) (H : Finset E) :
    Real.exp ((-2*t) * (Trials.successes A r H).card) ≤ damp r t A H := by
  rw [damp_pow,mul_comm,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*t))
    (show 0 ≤ 1-t by linarith)
  nlinarith [mul_le_mul_of_nonneg_left ht' ht]

theorem lower_tail (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hr : ∀ i ∈ A, t * row r A (r i) ≤ mass (r i) / 2) :
    prob (univ.filter fun H : Finset E =>
      ¬mean r A / 8 ≤ (Trials.successes A r H).card) ≤ Real.exp (-t * mean r A / 4) := by
  have hu : t ≤ 1 := by linarith
  have hd (H) (h : ¬mean r A / 8 ≤ (Trials.successes A r H).card) :
      Real.exp (-t * mean r A / 4) ≤ damp r t A H := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (damp_min r ht ht' A H)
    linarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le ht]
  have hm := Trials.markov (univ.filter fun H : Finset E =>
    ¬mean r A / 8 ≤ (Trials.successes A r H).card) (damp r t A)
    (damp_nn r hu A) (fun H h => hd H (mem_filter.mp h).2)
  apply le_of_mul_le_mul_right (hm.trans ?_) (Real.exp_pos (-t * mean r A / 4))
  rw [← Real.exp_add,show -t * mean r A / 4 + -t * mean r A / 4 = -t * mean r A / 2 by ring,
    div_le_iff₀ (by positivity)]
  exact laplace r ht hu hr

theorem exponential {x : ℝ} (hx : 0 < x) (hm : 16*x ≤ mean r A)
    (hr : ∀ i ∈ A, 16*x * row r A (r i) ≤ mean r A * mass (r i)) :
    prob (univ.filter fun H : Finset E =>
      ¬mean r A / 8 ≤ (Trials.successes A r H).card) ≤ Real.exp (-2*x) := by
  have hn : 0 < mean r A := by linarith
  have ht : 8*x/mean r A ≤ 1/2 := by rw [div_le_iff₀ hn]; linarith
  refine le_trans (lower_tail r (by positivity) ht ?_) ?_
  · intro i hi
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith only [hr i hi]
  apply le_of_eq
  congr 1
  field_simp
  ring

end
end Typical.Dependent
