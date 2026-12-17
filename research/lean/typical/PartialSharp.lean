import PartialUpper

/-!
# Sharp effective-rate theorem
-/
namespace Typical.Partial
open Finset Filter Induced
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {M : ℕ → ℕ} {d : ℕ → ℝ} {α : ℝ}

/-- Select increasing levels of precision without imposing a common
convergence speed on the fixed-slack constructions. -/
theorem diagonalize {Q : ℕ → ℕ → Prop}
    (h : ∀ i, ∀ᶠ n : ℕ in atTop, Q i n) :
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧ ∀ᶠ n : ℕ in atTop, Q (i n) n := by
  let feasible := fun n => (range (n+1)).filter fun i => Q i n
  let choice := fun n => if hn : (feasible n).Nonempty then (feasible n).max' hn else 0
  have ready (i : ℕ) : ∀ᶠ n : ℕ in atTop, i ∈ feasible n := by
    filter_upwards [h i, eventually_ge_atTop i] with n hq hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),hq⟩
  refine ⟨choice, tendsto_atTop.mpr ?_, ?_⟩
  · intro i
    filter_upwards [ready i] with n hn
    rw [show choice n = (feasible n).max' ⟨i,hn⟩ by unfold choice; rw [dif_pos ⟨i,hn⟩]]
    exact le_max' _ _ hn
  · filter_upwards [ready 0] with n hn
    have hmem : choice n ∈ feasible n := by
      unfold choice
      rw [dif_pos ⟨0,hn⟩]
      exact max'_mem _ _
    exact (mem_filter.mp hmem).2

theorem collect {z : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((T n).card:ℝ) ≤ (2:ℝ)^((z+ε) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (T n) (M n) (d n))) atTop (𝓝 1)) :
    ∃ (T : ∀ n, Dictionary n) (η : ℕ → ℝ), (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, ((T n).card:ℝ) ≤ (2:ℝ)^((z+η n)*n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (T n) (M n) (d n))) atTop (𝓝 1) := by
  let s := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hs : ∀ i, 0 < s i := fun i => by unfold s; positivity
  choose A hcard hprob using fun i => h (s i) (hs i)
  have both (i : ℕ) : ∀ᶠ n : ℕ in atTop,
      ((A i n).card : ℝ) ≤ (2 : ℝ)^((z+s i)*n.choose k) ∧
        1-s i ≤ prob (successes (edges n k) (A i n) (M n) (d n)) :=
    (hcard i).and ((hprob i).eventually_const_le (sub_lt_self 1 (hs i)))
  obtain ⟨i,hi,hu⟩ := diagonalize both
  have ht : Tendsto (fun n => s (i n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hi
  have ht' := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at ht'
  exact ⟨fun n => A (i n) n,fun n => s (i n),fun n => hs (i n),ht,
    hu.mono (fun _ h => h.1),tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' tendsto_const_nhds
      (hu.mono fun _ h => h.2) (Eventually.of_forall fun _ => prob_le_one _)⟩

/-- Effective rate log(M/(1-d))/r. Allows d to tend to zero or to one. -/
theorem threshold (hk : 2 ≤ k) (hα : 0 ≤ α) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n < 1)
    (rate : Effective k M d α) (slow : Slow k d) :
    (∀ ε : ℝ, 0 < ε → ∀ T : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((T n).card:ℝ) ≤ (2:ℝ)^((Real.exp (-(k:ℝ)*α)-ε)*n.choose k)) →
      Tendsto (fun n => prob (successes (edges n k) (T n) (M n) (d n))) atTop (𝓝 0)) ∧
    (∃ (T : ∀ n, Dictionary n) (η : ℕ → ℝ), (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, ((T n).card:ℝ) ≤ (2:ℝ)^((Real.exp (-(k:ℝ)*α)+η n)*n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (T n) (M n) (d n))) atTop (𝓝 1)) := by
  refine ⟨fun _ he => lower hk hα he hM (hd.mono fun _ h => ⟨h.1.le,h.2⟩) rate,
    collect ?_⟩
  intro ε he
  rcases hα.eq_or_lt with h | h
  · subst α
    exact zero_upper k he hM hd
  exact window_upper hk h he hM hd rate slow

end
end Typical.Partial
