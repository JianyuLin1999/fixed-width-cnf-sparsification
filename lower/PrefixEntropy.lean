import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Counting words from average sizes of consecutive prefix fibers. The trial type can be
pairs consisting of an accepted word and an order in which its coordinates are read. -/
namespace Phase3.PrefixEntropy

private theorem telescope (f : ℕ → ℝ) (t : ℕ) :
    (∑ j ∈ Finset.range t, (f j - f (j+1))) = f 0 - f t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih]; ring

/-- Each trial starts with all `N` words in one fiber and ends with one word.
If the mean of the sum of successive fiber-size ratios is at most `t*B`,
there are at most `B^t` words. No independence of successive coordinates is assumed. -/
theorem count_of_prefix_ratios {I : Type*} [Fintype I] [Nonempty I]
    (t : ℕ) (N B : ℝ) (hB : 0 < B) (mass : I → ℕ → ℝ)
    (positive : ∀ q j, j ≤ t → 0 < mass q j) (root : ∀ q, mass q 0 = N)
    (singleton : ∀ q, mass q t = 1)
    (mean : (∑ q, ∑ j ∈ Finset.range t, mass q j / mass q (j+1)) ≤
      (Fintype.card I:ℝ)*(t*B)) : N ≤ B^t := by
  classical
  obtain ⟨q,hq⟩ : ∃ q, (∑ j ∈ Finset.range t, mass q j / mass q (j+1)) ≤ t*B := by
    by_contra! h
    have less := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
      (fun q _ => h q)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at less
    linarith only [less, mean]
  have Npos : 0 < N := root q ▸ positive q 0 (Nat.zero_le _)
  have localBound (j : ℕ) (hj : j ∈ Finset.range t) :
      Real.log (mass q j) - Real.log (mass q (j+1)) - Real.log B ≤
        (mass q j / mass q (j+1))/B - 1 := by
    have a := positive q j (Nat.le_of_lt (Finset.mem_range.mp hj))
    have b := positive q (j+1) (Finset.mem_range.mp hj)
    have h := Real.log_le_sub_one_of_pos (div_pos (div_pos a b) hB)
    rwa [Real.log_div (div_ne_zero a.ne' b.ne') hB.ne', Real.log_div a.ne' b.ne'] at h
  have hsum := Finset.sum_le_sum localBound
  have lhs : (∑ j ∈ Finset.range t, (Real.log (mass q j) - Real.log (mass q (j+1)) - Real.log B)) =
      Real.log N - t*Real.log B := by
    rw [Finset.sum_sub_distrib, telescope (fun j => Real.log (mass q j)), root, singleton]
    simp
  have rhs : (∑ j ∈ Finset.range t, ((mass q j / mass q (j+1))/B - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact sub_nonpos.mpr ((div_le_iff₀ hB).2 hq)
  rw [lhs] at hsum
  apply (Real.log_le_log_iff Npos (pow_pos hB t)).mp
  rw [Real.log_pow]
  linarith only [hsum.trans rhs]

#print axioms count_of_prefix_ratios
end Phase3.PrefixEntropy
