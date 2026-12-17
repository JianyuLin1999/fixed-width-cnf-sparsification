import StackCount

/-!
# Counting independent digit choices consistent with pinned physical points
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}


variable [Fintype I] [DecidableEq I]

theorem fixed_count (R : Finset I) (b : I → Fin g) :
    (g:ℝ)^R.card * (∑ y : I → Fin g, if ∀ i ∈ R, y i = b i then (1:ℝ) else 0) =
      (Fintype.card (I → Fin g):ℝ) := by
  let f := fun i j => if i ∈ R → j = b i then (1:ℝ) else 0
  have he (i : I) : (if i ∈ R then (g:ℝ) else 1) * (∑ j, f i j) = g := by
    by_cases hi : i ∈ R <;> simp [f,hi]
  have h := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => he i)
  rw [prod_mul_distrib,prod_ite_mem _ _ (fun _ => (g:ℝ)),univ_inter,
    prod_const,prod_const,Fintype.prod_sum,card_univ] at h
  simpa only [f,Fintype.prod_boole,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using h

theorem pins (Q : Finset V) (u : I → Fin g → V)
    (hu : ∀ i j a b, u i a = u j b → i = j ∧ a = b) :
    (g:ℝ)^Q.card * (∑ y : I → Fin g, if Q ⊆ univ.image (fun i => u i (y i))
      then (1:ℝ) else 0) ≤ (Fintype.card (I → Fin g):ℝ) := by
  by_cases h : ∃ y : I → Fin g, Q ⊆ univ.image fun i => u i (y i)
  · obtain ⟨b,hb⟩ := h
    let R := univ.filter fun i => u i (b i) ∈ Q
    have he : R.image (fun i => u i (b i)) = Q := by
      ext v
      constructor
      · intro hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hi).2
      intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp (hb hv)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
    have hc : R.card = Q.card := by
      apply Eq.trans _ (congrArg card he)
      exact (card_image_of_injective _ (fun i j hij => (hu i j _ _ hij).1)).symm
    rw [← fixed_count R b,← hc]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
    split_ifs with h₁ h₂ <;> try norm_num
    exfalso
    apply h₂
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_image.mp (h₁ (mem_filter.mp hi).2)
    obtain ⟨rfl,hh⟩ := hu _ _ _ _ hj
    exact hh
  push Not at h
  simp [h]

end
end Robust.Explicit
