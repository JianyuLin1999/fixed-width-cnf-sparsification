import WordBounds

/-!
# Probability of missing a cell
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

def size (ι J : Type) [Fintype ι] [Fintype J] : ℝ :=
  Fintype.card (ι → J) / (Fintype.card J:ℝ)

variable [AddGroup J]

theorem size_nonneg : 0 ≤ size ι J := by unfold size; positivity

theorem real_cell (e : ι × J) : ((cell e).card:ℝ) = size ι J := by
  unfold size
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast cell_size e

theorem absent_eq (e : ι × J) (t : ℝ) :
    law univ t (absent (cell e)) = Real.exp (size ι J * -t) := by
  rw [absent_law (subset_univ _),real_cell]

theorem small_D (e : ι × J) (ht : 0 ≤ t) :
    D (test ι J) univ t ∅ ≤ t * size ι J := by
  have h : Real.exp (size ι J * -t) ≤ Z (test ι J) univ t ∅ := by
    rw [← absent_eq e t]
    exact law_mono ht fun _ _ => one_le_ok (by rw [holes_empty]; exact mem_univ e)
  have hh := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hh
  unfold D
  linarith

theorem Z_upper (ht : 0 ≤ t) (A : Finset (ι → J)) :
    Z (test ι J) univ t A ≤
      (holes A).card * Real.exp (size ι J * -t) +
      law (univ : Finset (ι → J)) t (thin (Fintype.card (ι × J))) := by
  have h := law_mono (W:=univ) (f:=fun X => okay (test ι J) (A ∪ X))
    (g:=fun X => (∑ e ∈ holes A, absent (cell e) X) + thin (Fintype.card (ι × J)) X)
    ht fun X _ => union_est A X
  rw [law_add',law_sum _ (fun e => absent (cell e))] at h
  simpa only [Z,absent_eq,sum_const,nsmul_eq_mul] using h

variable [Nontrivial J]

theorem two_miss (ht : 0 ≤ t) {e f : ι × J} (h : e ≠ f) :
    law univ t (absent (cell e ∪ cell f)) ≤
      Real.exp (size ι J * (-t/2)) * Real.exp (size ι J * -t) := by
  rw [absent_law (subset_univ _),← Real.exp_add,Real.exp_le_exp]
  have hh : 2*((cell e).card:ℝ)+(cell f).card ≤ 2*((cell e ∪ cell f).card:ℝ) := by
    exact_mod_cast cell_pair h
  rw [real_cell,real_cell] at hh
  linarith [mul_le_mul_of_nonneg_right hh ht]

theorem diff_mass (ht : 0 ≤ t)
    (h : Fintype.card (ι × J) * Real.exp (size ι J * (-t/2)) ≤ 1/2)
    (E : Finset (ι × J)) (e : ι × J) :
    Real.exp (size ι J * -t) / 2 ≤ law univ t (diff E e) := by
  unfold diff
  rw [law_sub',absent_eq,law_sum _ (fun f => absent (cell e ∪ cell f))]
  let a := Real.exp (size ι J * (-t/2))
  let b := Real.exp (size ι J * -t)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hh : (∑ f ∈ E.erase e, law univ t (absent (cell e ∪ cell f))) ≤
      Fintype.card (ι × J) * (a*b) := by
    refine le_trans (sum_le_card_nsmul _ _ (a*b) (fun f hf => two_miss ht (mem_erase.mp hf).1.symm)) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (mul_nonneg ha hb)
  change b/2 ≤ b - _
  rw [← mul_assoc] at hh
  linarith [hh.trans (mul_le_mul_of_nonneg_right h hb)]

theorem Z_lower (ht : 0 ≤ t)
    (h : Fintype.card (ι × J) * Real.exp (size ι J * (-t/2)) ≤ 1/2)
    (A : Finset (ι → J)) :
    (holes A).card * (Real.exp (size ι J * -t)/2) ≤ Z (test ι J) univ t A := by
  have hh : (∑ _e ∈ holes A, Real.exp (size ι J * -t)/2) ≤
      law univ t (fun X => ∑ e ∈ holes A, diff (holes A) e X) := by
    rw [law_sum]
    exact sum_le_sum fun e _ => diff_mass ht h _ e
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (law_mono ht (fun X _ => bonferroni A X))

end
end Flagship.Containers.Routing.Sprinkle.Words
