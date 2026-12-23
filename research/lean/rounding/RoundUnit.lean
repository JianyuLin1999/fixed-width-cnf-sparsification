import RoundDense

/-!
# Rounding unit fractional covers at identical prices
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def billable (A : Graph V) (b : Finset V → ℝ) (t : ℝ) (S : Finset V) :=
  if S ∈ A then t * b S else 0

theorem billable_nn (ht : 0 ≤ t) (hb : ∀ S ∈ A, 0 ≤ b S) :
    ∀ S, 0 ≤ billable A b t S := by
  intro S
  unfold billable
  split
  · exact mul_nonneg ht (hb S ‹_›)
  exact le_rfl

theorem full_mul (A : Graph V) (b : Finset V → ℝ) (t : ℝ) (E : Finset V) :
    full A (billable A b t) E = t * full A b E := by
  unfold full
  rw [mul_sum]
  exact sum_congr rfl fun _ h => by simp [billable,h,mul_ite]

theorem fractional_mul (A : Graph V) (b : Finset V → ℝ) (q : V → ℝ) (t : ℝ) :
    fractional A (billable A b t) q = t * fractional A b q := by
  unfold fractional
  rw [mul_sum]
  exact sum_congr rfl fun _ h => by simp [billable,h,mul_assoc]

/-- Unit fractional covers lose a linear factor in target rank and a
logarithmic factor in the size of a test. -/
theorem rounding [Fintype V] (hk : 0 < k) (hr : 0 < r) (hq : ∀ v, 0 ≤ q v)
    (hb : ∀ S ∈ A, 0 ≤ b S) (hn : ∀ S ∈ A, S.Nonempty) (hs : ∀ S ∈ A, S.card ≤ k)
    (he : ∀ E ∈ H, E.Nonempty) (hm : ∀ E ∈ H, E.card ≤ r)
    (hd : ∀ E ∈ H, 1 ≤ full A b E) :
    ∃ G, Covers G H ∧ price q G ≤
      ((r:ℝ) - 1/2) * factor k * fractional A b q := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have ht : 0 ≤ (r:ℝ) - 1/2 := by linarith
  have hf : ∀ E ∈ H, (E.card:ℝ) - 1/2 ≤ full A (billable A b (r-1/2)) E := by
    intro E h
    rw [full_mul]
    exact (sub_le_sub (Nat.cast_le.mpr (hm E h)) le_rfl).trans
      (le_mul_of_one_le_right ht (hd E h))
  obtain ⟨G,hg,hc⟩ := dense hk hq (billable_nn ht hb) hn hs he hf
  refine ⟨G,hg,hc.trans_eq ?_⟩
  rw [fractional_mul]
  ring

end
end Flagship.Containers.Routing.Rounding
