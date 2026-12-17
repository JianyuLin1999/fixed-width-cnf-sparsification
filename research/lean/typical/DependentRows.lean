import LaplaceBits

/-!
# A row version of the lower tail inequality

The hypothesis bounds the total joint success probability in each
dependency row. The diagonal may be included.
-/
namespace Typical.Dependent
open Finset Trials
open scoped Classical
noncomputable section
variable {E I : Type*} [DecidableEq E] {t : ℝ} {A B : Finset I} {i : I} {F : Finset E}

def mass (F : Finset E) := 1/(2:ℝ)^F.card
omit [DecidableEq E] in
theorem mass_pos (F : Finset E) : 0 < mass F := by unfold mass; positivity

def touches (r : I → Finset E) (A : Finset I) (F : Finset E) :=
  A.filter (fun j => ¬Disjoint (r j) F)

def row (r : I → Finset E) (A : Finset I) (F : Finset E) :=
  ∑ j ∈ touches r A F, mass (F ∪ r j)

variable (r : I → Finset E)

theorem row_mono (h : B ⊆ A) (F : Finset E) : row r B F ≤ row r A F :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) (fun _ _ _ => (mass_pos _).le)

variable [Fintype E]

theorem row_saving (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : t * row r A F ≤ mass F / 2) :
    mass F / 2 * ∑ H : Finset E, damp r t A H ≤ ∑ H ∈ hosts F, damp r t A H := by
  let B := A.filter fun j => Disjoint (r j) F
  have hb : B ⊆ A := filter_subset _ _
  have hf : ∀ j ∈ B, Disjoint (r j) F := fun j h => (mem_filter.mp h).2
  have he : A \ B = touches r A F := by
    ext j
    simp [B,touches]
    exact fun h => Or.inl h
  let S := ∑ H : Finset E, damp r t B H
  have hn : 0 ≤ S := sum_nonneg fun H _ => damp_nn r ht' _ _
  have hu : ∑ j ∈ A \ B, ∑ H ∈ hosts (F ∪ r j), damp r t B H ≤ row r A F * S := by
    rw [he,row,sum_mul]
    exact sum_le_sum fun j _ => weighed_le _ _ (damp_anti r ht ht' B)
  apply le_trans _ (deficit r ht ht' hb F)
  rw [weighed_eq _ _ (damp_fixed r hf)]
  calc
    _ ≤ mass F / 2 * S := mul_le_mul_of_nonneg_left
      (sum_le_sum fun H _ => damp_mono r ht ht' hb H) (by have := mass_pos F; positivity)
    _ ≤ mass F * S - t * (row r A F * S) := by
      linarith only [mul_le_mul_of_nonneg_right hr hn]
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hu ht) _

def mean (r : I → Finset E) (A : Finset I) := ∑ i ∈ A, mass (r i)

theorem laplace (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : ∀ i ∈ A, t * row r A (r i) ≤ mass (r i) / 2) :
    ∑ H : Finset E, damp r t A H ≤
      Real.exp (-t * mean r A / 2) * 2^(Fintype.card E) := by
  induction A using Finset.induction_on with
  | empty =>
    simp [damp,mean,Fintype.card_finset]
  | @insert i A hi ih =>
    have hh (j) (hj : j ∈ insert i A) : t * row r A (r j) ≤ mass (r j) / 2 :=
      (mul_le_mul_of_nonneg_left (row_mono r (subset_insert i A) _) ht).trans (hr j hj)
    have hs := row_saving r ht ht' (hh i (mem_insert_self _ _))
    have htA := ih fun j hj => hh j (mem_insert_of_mem hj)
    have he : hosts (∅ : Finset E) = univ := by ext; simp
    have hstep := insertion r hi (∅ : Finset E) t
    rw [he,empty_union] at hstep
    rw [hstep]
    let S := ∑ H : Finset E, damp r t A H
    have hz : 0 ≤ S := sum_nonneg fun H _ => damp_nn r ht' _ _
    calc
      _ ≤ (-t * mass (r i) / 2 + 1) * S := by
        dsimp only [S]
        linarith only [mul_le_mul_of_nonneg_left hs ht]
      _ ≤ Real.exp (-t * mass (r i) / 2) * S :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hz
      _ ≤ _ := by
        rw [show mean r (insert i A) = mass (r i) + mean r A from sum_insert hi,
          mul_add,add_div,Real.exp_add,mul_assoc]
        exact mul_le_mul_of_nonneg_left htA (Real.exp_pos _).le

end
end Typical.Dependent
