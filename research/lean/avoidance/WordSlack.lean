import WordProject

/-!
# One extra missing word suffices at large projected intensity
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

theorem tiny (V : Type) [Fintype V] (ht : 0 ≤ t) (hn : Fintype.card V ≤ t) (a : ℝ) :
    law (univ : Finset V) t (thin (Fintype.card V - a - 1)) ≤ Real.exp (a * -t) := by
  have hh : odds t ≤ Real.exp t * odds 1 := by
    have h : 1 ≤ odds 1 := by unfold odds; linarith [Real.add_one_le_exp 1]
    have hk := mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
    unfold odds at *
    linarith
  apply le_trans (tilt_small _ ht (by norm_num : (0:ℝ) ≤ 1) ht hh _)
  rw [card_univ,Real.exp_le_exp]
  linarith

variable [AddGroup J] [Nontrivial J] [Nonempty ι] {l : ℕ}

theorem slack (hl : 0 < l) (hn : 4*Fintype.card J ≤ Fintype.card (ι → J))
    {Y : Finset (Sheet ι J l)} (hy : Legal (spread ι J l) Y) (hh : holes (downstairs Y) = ∅) :
    ((downstairs Y).card:ℝ) ≤ Fintype.card (ι → J) - size ι J - 1 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ι × J))
  have h₁ : 2*(cell e).card ≤ Fintype.card (ι → J) :=
    (Nat.mul_le_mul_right _ (show 2 ≤ Fintype.card J from Fintype.one_lt_card)).trans_eq
      (cell_size e)
  have h₂ := card_sdiff_add_card_eq_card (subset_univ (downstairs Y))
  rw [card_univ] at h₂
  have he : (downstairs Y).card + (cell e).card + 1 ≤ Fintype.card (ι → J) := by
    by_contra! h
    have hs : (univ \ downstairs Y).card ≤ (cell e).card := by omega
    have hu : (downstairs Y).card ≤ Y.card := card_image_le
    exact find_edge hl (by omega) hh
      ((Nat.mul_le_mul_left _ hs).trans_eq (cell_size e)) hy
  have h₃ : ((downstairs Y).card:ℝ) + (cell e).card + 1 ≤ Fintype.card (ι → J) := by
    exact_mod_cast he
  rw [real_cell] at h₃
  linarith

theorem sheet_union (hl : 0 < l) (hn : 4*Fintype.card J ≤ Fintype.card (ι → J))
    (A X : Finset (Sheet ι J l)) :
    okay (spread ι J l) (A ∪ X) ≤
      (∑ e ∈ holes (downstairs A), absent (cell e) (downstairs X)) +
      thin (Fintype.card (ι → J) - size ι J - 1) (downstairs X) := by
  have h₀ : 0 ≤ ∑ e ∈ holes (downstairs A), absent (cell e) (downstairs X) :=
    sum_nonneg fun _ _ => absent_nn
  have ht : 0 ≤ thin (Fintype.card (ι → J) - size ι J - 1) (downstairs X) := mark_nonneg _
  by_cases h : Legal (spread ι J l) (A ∪ X)
  · rw [okay,if_pos h]
    rcases eq_empty_or_nonempty (holes (downstairs (A ∪ X))) with h'|⟨e,he⟩
    · have h₁ := slack hl hn h h'
      have h₂ : (downstairs X).card ≤ (downstairs (A ∪ X)).card :=
        card_le_card (image_subset_image subset_union_right)
      rw [thin,mark,if_pos ((Nat.cast_le.mpr h₂).trans h₁)]
      exact le_add_of_nonneg_left h₀
    · rw [project_add] at he
      obtain ⟨he,h⟩ := holes_union.mp he
      have hs := single_le_sum (f:=fun f => absent (cell f) (downstairs X)) (fun _ _ => absent_nn) he
      apply le_add_of_le_of_nonneg _ ht
      simpa [absent,h] using hs
  · rw [okay,if_neg h]
    exact add_nonneg h₀ ht

end
end Flagship.Containers.Routing.Sprinkle.Words
