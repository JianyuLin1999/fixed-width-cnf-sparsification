import RowClique

/-!
# A two-sided scale for the number of trials

The row bound also gives the lower bound on the mean needed by the tail
estimate, because the diagonal contributes the probability of one test.
-/
namespace Typical.Dense
open Finset Extensions Moments Dependent Induced Signal
open scoped Classical
noncomputable section
variable {n s j : ℕ} {X U : Point n}

structure RangeOK (n s j : ℕ) : Prop where
  npos : 0 < n
  spos : 0 < s
  length : 2 ≤ j
  fits : j ≤ s
  collision : (j:ℝ)^2 ≤ 1/2 * s
  step : Z s j * slope j ≤ 1
  row : 64*(n:ℝ)*(j+1) * Z s j ^ 2 ≤ 1

theorem RangeOK.sparse (h : RangeOK n U.card j) (X) (hx : X ∈ U.powersetCard j) :
    16*(n:ℝ) * Dependent.row (edges n 2) (U.powersetCard j) (edges n 2 X) ≤
      Dependent.mean (edges n 2) (U.powersetCard j) * mass (edges n 2 X) := by
  have hr := row_clique h.spos (mem_powersetCard.mp hx).2 h.step
  rw [restricted_mean]
  apply (mul_le_mul_of_nonneg_left hr (show 0 ≤ 16*(n:ℝ) by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mass_pos _).le
  apply le_trans _ (expected_lower (by decide : 0 < 2) h.spos h.fits h.collision)
  linarith only [mul_le_mul_of_nonneg_right h.row (ideal_pos h.spos 2 0 j).le]

theorem RangeOK.enough (h : RangeOK n U.card j) :
    16*(n:ℝ) ≤ Dependent.mean (edges n 2) (U.powersetCard j) := by
  obtain ⟨X,hx⟩ := powersetCard_nonempty.mpr h.fits
  have hn : (edges n 2 X).Nonempty := by
    rw [← card_pos,edges_card,(mem_powersetCard.mp hx).2]
    exact Nat.choose_pos h.length
  have hm : X ∈ touches (edges n 2) (U.powersetCard j) (edges n 2 X) := by
    exact mem_filter.mpr ⟨hx,fun hd => by
      obtain ⟨e,he⟩ := hn
      exact disjoint_left.mp hd he he⟩
  refine le_of_mul_le_mul_right (le_trans ?_ (h.sparse X hx)) (mass_pos _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := single_le_sum (s:=touches (edges n 2) (U.powersetCard j) (edges n 2 X))
    (f:=fun Y => mass (edges n 2 X ∪ edges n 2 Y)) (fun Y _ => (mass_pos _).le) hm
  rw [union_idempotent] at he
  exact he

def inside (H : Graph n 2) (U : Point n) (j : ℕ) :=
  Trials.successes (U.powersetCard j) (edges n 2) H

@[simp] theorem mem_inside {H : Graph n 2} :
    X ∈ inside H U j ↔ X ⊆ U ∧ X.card = j ∧ edges n 2 X ⊆ H := by
  simp [inside,Trials.successes,and_assoc]

theorem fixed (h : RangeOK n U.card j) :
    prob (fails (fun H => expected U.card 2 j / 8 ≤ (inside H U j).card)) ≤
      Real.exp (-2*n) := by
  rw [← restricted_mean]
  exact exponential (edges n 2) (Nat.cast_pos.mpr h.npos) h.enough h.sparse

end
end Typical.Dense
