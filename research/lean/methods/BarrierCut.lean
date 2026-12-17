import BarrierBias

/-!
# Truncated binomial laws on a finite set
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem truncated_order {f : Finset V → ℝ} (hf : Antitone f) (hy : 0 ≤ y)
    (hx : y ≤ x) (W : Finset V) (s : ℕ) :
    chunk W s x f * trunc W s y ≤ chunk W s y f * trunc W s x := by
  have hh : (∑ i ∈ range (s+1), ∑ j ∈ range (s+1),
      (x^i*sliceSum W i f * (y^j*W.card.choose j) +
      x^j*sliceSum W j f * (y^i*W.card.choose i))) ≤
      ∑ i ∈ range (s+1), ∑ j ∈ range (s+1),
        (y^i*sliceSum W i f * (x^j*W.card.choose j) +
        y^j*sliceSum W j f * (x^i*W.card.choose i)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => pair_swap hf hy hx i j
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f:=fun i j => x^j*sliceSum W j f * (y^i*W.card.choose i)),
      sum_comm (f:=fun i j => y^j*sliceSum W j f * (x^i*W.card.choose i))] at hh
  simp only [slice_expand,binomial,sum_mul_sum]
  linarith only [hh]

omit [DecidableEq V] in
theorem trunc_pos (hx : 0 ≤ x) (W : Finset V) (s : ℕ) : 0 < trunc W s x := by
  rw [binomial]
  apply sum_pos'
  · intro i _;positivity
  · exact ⟨0,mem_range.mpr (by omega),by simp⟩

omit [DecidableEq V] in
theorem trunc_le (hy : 0 ≤ y) (hx : y ≤ x) (W : Finset V) (s : ℕ) :
    trunc W s y ≤ trunc W s x := by
  rw [binomial,binomial]
  exact sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hx _) (by positivity)

omit [DecidableEq V] in
theorem trunc_bound (hx : 0 ≤ x) (hr : 1 ≤ R) (W : Finset V) (s : ℕ) :
    trunc W s x ≤ R^s * Real.exp (W.card * (x/R)) := by
  have hr' : 0 < R := by linarith
  have h₀ : 1 + x/R ≤ Real.exp (x/R) := by linarith [Real.add_one_le_exp (x/R)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (1+x/R)^W.card ≤ _ from (pow_le_pow_left₀ (by positivity) h₀ W.card).trans_eq
      (Real.exp_nat_mul _ _).symm) (by positivity))
  rw [trunc,chunk,←cube_eval,mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => by positivity))
  intro X hx'
  have hh := pow_le_pow_right₀ hr (mem_filter.mp hx').2
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [mul_one,div_pow,mul_div_cancel₀ _ (by positivity)]

end
end Flagship.Containers.Routing.RatioBound.Barrier
