import WordSlack

/-!
# The projected probability is controlled by missing cells
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {l : ℕ}

theorem sheet_one {e : ι × J} {X A : Finset (Sheet ι J l)} (he : e ∈ holes (downstairs A)) :
    absent (cell e) (downstairs X) ≤ okay (spread ι J l) (A ∪ X) := by
  by_cases h : Disjoint (cell e) (downstairs X)
  · have hl : e ∈ holes (downstairs (A ∪ X)) := by rw [project_add]; exact holes_union.mpr ⟨he,h⟩
    simp [absent,h,okay,legal_hole hl]
  · rw [absent,if_neg h,okay]
    split <;> simp

theorem sheet_lower (A X : Finset (Sheet ι J l)) :
    (∑ e ∈ holes (downstairs A), diff (holes (downstairs A)) e (downstairs X)) ≤
      okay (spread ι J l) (A ∪ X) := by
  have hp (e : ι × J) : diff (holes (downstairs A)) e (downstairs X) ≤ absent (cell e) (downstairs X) :=
    sub_le_self _ (sum_nonneg fun _ _ => absent_nn)
  rcases eq_empty_or_nonempty (holes (downstairs A ∪ downstairs X)) with h|⟨e,he⟩
  · apply le_trans _ (show 0 ≤ okay (spread ι J l) (A ∪ X) by unfold okay; split <;> simp)
    apply sum_nonpos
    intro e he
    have hd : ¬Disjoint (cell e) (downstairs X) := by
      intro hd
      have := holes_union.mpr ⟨he,hd⟩
      simp [h] at this
    exact (hp e).trans_eq (if_neg hd)
  · have ha := (holes_union.mp he).1
    rw [← sum_erase_add _ _ ha]
    exact add_le_of_nonpos_of_le (sum_nonpos fun _ hf => diff_le he (mem_erase.mp hf).1)
      ((hp e).trans (sheet_one ha))

variable [AddGroup J]

theorem sheet_cost (e : ι × J) (t : ℝ) (ht : 0 ≤ t) (l : ℕ) :
    D (spread ι J l) univ t ∅ ≤ t * (Fintype.card (Sheet ι J l) / (Fintype.card J:ℝ)) := by
  have h : Real.exp (size ι J * -(l*t)) ≤ Z (spread ι J l) univ t ∅ := by
    rw [← absent_eq e (l*t),← law_project]
    apply law_mono ht
    intro X _
    exact sheet_one (by simp [downstairs,holes])
  have hh := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp,size] at hh
  unfold D Sheet
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_div_right_comm]
  linarith

variable [Nontrivial J]

theorem low (ht : 0 ≤ t)
    (h : Fintype.card (ι × J) * Real.exp (size ι J * (-(l*t)/2)) ≤ 1/2)
    (A : Finset (Sheet ι J l)) :
    (holes (downstairs A)).card * (Real.exp (size ι J * -(l*t))/2) ≤
      Z (spread ι J l) univ t A := by
  let U := holes (downstairs A)
  have hh : (∑ _e ∈ U, Real.exp (size ι J * -(l*t))/2) ≤
      law univ (l*t) (fun X => ∑ e ∈ U, diff U e X) := by
    rw [law_sum]
    exact sum_le_sum fun e _ => diff_mass (by positivity) h _ e
  rw [sum_const,nsmul_eq_mul,← law_project] at hh
  exact hh.trans (law_mono ht (fun X _ => sheet_lower A X))

theorem high [Nonempty ι] (ht : 0 ≤ t) (hl : 0 < l)
    (hn : 4*Fintype.card J ≤ Fintype.card (ι → J)) (hb : Fintype.card (ι → J) ≤ l*t)
    (A : Finset (Sheet ι J l)) :
    Z (spread ι J l) univ t A ≤
      ((holes (downstairs A)).card+1) * Real.exp (size ι J * -(l*t)) := by
  let f (X : Finset (ι → J)) :=
    (∑ e ∈ holes (downstairs A), absent (cell e) X) + thin (Fintype.card (ι → J)-size ι J-1) X
  have hh : Z (spread ι J l) univ t A ≤ law univ t (fun X => f (downstairs X)) :=
    law_mono ht (fun X _ => sheet_union hl hn A X)
  rw [law_project] at hh
  unfold f at hh
  rw [law_add',law_sum _ (fun e => absent (cell e))] at hh
  simp only [absent_eq,sum_const,nsmul_eq_mul] at hh
  rw [add_mul,one_mul]
  exact hh.trans (add_le_add le_rfl (tiny _ (by positivity) hb _))

end
end Flagship.Containers.Routing.Sprinkle.Words
