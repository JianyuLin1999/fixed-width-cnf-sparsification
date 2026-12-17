import WordTest

/-!
# Pointwise bounds on the avoidance indicator
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

omit [Fintype J] in
theorem absent_nn {Y X : Finset (ι → J)} : 0 ≤ absent Y X := by
  unfold absent
  split <;> simp

theorem ok_nn {Y : Finset (ι → J)} : 0 ≤ okay (test ι J) Y := by
  unfold okay
  split <;> simp

theorem one_le_ok {e : ι × J} {X A : Finset (ι → J)} (he : e ∈ holes A) :
    absent (cell e) X ≤ okay (test ι J) (A ∪ X) := by
  by_cases h : Disjoint (cell e) X
  · simp [absent,h,okay,of_hole (holes_union.mpr ⟨he,h⟩)]
  · simpa [absent,h] using (ok_nn (Y:=A ∪ X))

theorem union_est (A X : Finset (ι → J)) :
    okay (test ι J) (A ∪ X) ≤
      (∑ e ∈ holes A, absent (cell e) X) + thin (Fintype.card (ι × J)) X := by
  have hn : 0 ≤ ∑ e ∈ holes A, absent (cell e) X := sum_nonneg fun _ _ => absent_nn
  have ht : 0 ≤ thin (Fintype.card (ι × J)) X := mark_nonneg _
  by_cases hl : Legal (test ι J) (A ∪ X)
  · rw [okay,if_pos hl]
    rcases eq_empty_or_nonempty (holes (A ∪ X)) with h|⟨e,he⟩
    · have hX : X.card ≤ Fintype.card (ι × J) :=
        (card_le_card subset_union_right).trans (legal_or hl h).le
      rw [thin,mark,if_pos (show (X.card:ℝ) ≤ Fintype.card (ι × J) by exact_mod_cast hX)]
      exact le_add_of_nonneg_left hn
    · obtain ⟨he,h⟩ := holes_union.mp he
      have hs := single_le_sum (f:=fun f => absent (cell f) X) (fun _ _ => absent_nn) he
      apply le_add_of_le_of_nonneg _ ht
      simpa [absent,h] using hs
  · rw [okay,if_neg hl]
    exact add_nonneg hn ht

def diff (E : Finset (ι × J)) (e : ι × J) (X : Finset (ι → J)) :=
  absent (cell e) X - ∑ f ∈ E.erase e, absent (cell e ∪ cell f) X

theorem diff_le {A X : Finset (ι → J)} {e : ι × J} (he : e ∈ holes (A ∪ X))
    {f : ι × J} (hf : f ≠ e) : diff (holes A) f X ≤ 0 := by
  apply sub_nonpos.mpr
  have h := single_le_sum (f:=fun g => absent (cell f ∪ cell g) X) (fun _ _ => absent_nn)
    (mem_erase.mpr ⟨hf.symm,(holes_union.mp he).1⟩)
  simpa only [absent,disjoint_union_left,(holes_union.mp he).2,and_true] using h

theorem bonferroni (A X : Finset (ι → J)) :
    (∑ e ∈ holes A, diff (holes A) e X) ≤ okay (test ι J) (A ∪ X) := by
  have hp (e : ι × J) : diff (holes A) e X ≤ absent (cell e) X :=
    sub_le_self _ (sum_nonneg fun _ _ => absent_nn)
  rcases eq_empty_or_nonempty (holes (A ∪ X)) with h|⟨e,he⟩
  · apply le_trans _ ok_nn
    apply sum_nonpos
    intro e he
    have hd : ¬Disjoint (cell e) X := by
      intro hd
      have := holes_union.mpr ⟨he,hd⟩
      simp [h] at this
    exact (hp e).trans_eq (if_neg hd)
  · have ha := (holes_union.mp he).1
    rw [← sum_erase_add _ _ ha]
    exact add_le_of_nonpos_of_le (sum_nonpos fun _ hf => diff_le he (mem_erase.mp hf).1)
      ((hp e).trans (one_le_ok ha))

end
end Flagship.Containers.Routing.Sprinkle.Words
