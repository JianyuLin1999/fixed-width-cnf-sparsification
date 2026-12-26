import LogRankPins

/-!
# Logarithmic estimates, including degenerate ranks and empty edges
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem low_rank_log (hr : r < 2) : log r = 0 := by
  interval_cases r <;> simp

theorem low_rank (hr : r < 2) (hh : ranked H W r) : ranked H W 1 :=
  fun E he => ⟨(hh E he).1,(hh E he).2.1,(hh E he).2.2.trans (by omega)⟩

/-- All positive prices and all sampling probabilities in the indicated range.
The empty edge is allowed. Every nonempty test cover must have cost at least x. -/
theorem logarithmic_avoidance (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ r)
    (hq : 0 < q) (hl : 2^(60:ℕ)*log r*q ≤ p) (hp : p ≤ 1) (hx : Heavy q x H) :
    coin W p (okay H) ≤ exp (-(p*x/(3*q))) := by
  classical
  have h₀ : 0 ≤ p := by
    rcases lt_or_ge r 2 with hr|hr
    · simpa [low_rank_log hr] using hl
    exact (mul_pos (scale_pos r) hq).le.trans
      ((mul_le_mul_of_nonneg_right (scale_le_log hr) hq.le).trans hl)
  by_cases he : ∅ ∈ H
  · have heq : okay H = fun _ => 0 := by
      funext X
      exact if_neg (fun hu : Legal H X => hu ∅ he (empty_subset _))
    rw [heq]
    exact (avg_const W p 0).le.trans (exp_pos _).le
  have hh : ranked H W r := by
    intro E hE
    exact ⟨nonempty_iff_ne_empty.mpr (by rintro rfl; contradiction),hr _ hE⟩
  rcases lt_or_ge r 2 with h|h
  · rcases le_or_gt x 0 with hx₀|hx₀
    · exact (coin_le_one H W h₀ hp).trans (one_le_exp_iff.mpr
        (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos h₀ hx₀) (by positivity))))
    refine (pins_bound (low_rank h hh) hq h₀ hp hx).trans (exp_le_exp.mpr (neg_le_neg ?_))
    exact div_le_div_of_nonneg_left (by positivity) hq (by linarith)
  exact avoidance hh hq ((mul_le_mul_of_nonneg_right (scale_le_log h) hq.le).trans hl) hp hx

theorem one_three (r : ℕ) : Window.Estimate.{u} r (2^(60:ℕ)*log r) := by
  intro U _ D A h q δ p hq hqd _ hp hp' hx
  have hd := hq.trans hqd
  have h₀ : 0 ≤ p := by
    rcases lt_or_ge r 2 with hr|hr
    · simpa [low_rank_log hr] using hp
    exact (mul_pos (scale_pos r) hq).le.trans
      ((mul_le_mul_of_nonneg_right (scale_le_log hr) hq.le).trans hp)
  refine (logarithmic_avoidance (fun E he => (h E he).2) hq hp hp' hx).trans
    (exp_le_exp.mpr (neg_le_neg ?_))
  rw [le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ p*δ*q*D.card by positivity]

end
end Flagship.Containers.Routing.Erasure
